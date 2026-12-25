"""Zero-dependency independent Python reference evaluator for Reconfigurable Action Theories (RAT).

Paper: Jianmin Ji, "Reconfigurable Action Theories: A Formal Foundation for
Dynamically Composable Agent Harnesses" (arXiv:2611.12300, 2026).

Implements an independent executable reference evaluator mirroring the Pure-Init Lean 4.37.0
semantics in `lean/ActionCert/`, plus polynomial-time `check_rat_extension` and
`check_joint_commutativity` guards for Connectome Harness2 dynamic module composition.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass

Fluent = int
ModId = int
Valuation = Callable[[Fluent], bool]


@dataclass(frozen=True)
class Lit:
    fluent: Fluent
    pos: bool

    def neg(self) -> Lit:
        return Lit(self.fluent, not self.pos)


@dataclass(frozen=True)
class Head:
    kind: str  # "bot" | "lit"
    lit: Lit | None = None

    @staticmethod
    def bot() -> Head:
        return Head("bot", None)

    @staticmethod
    def of_lit(lit: Lit) -> Head:
        return Head("lit", lit)


@dataclass(frozen=True)
class Formula:
    kind: str  # "top" | "bot" | "atom" | "neg" | "and" | "or"
    fluent: Fluent | None = None
    left: Formula | None = None
    right: Formula | None = None

    @staticmethod
    def top() -> Formula:
        return Formula("top")

    @staticmethod
    def bot() -> Formula:
        return Formula("bot")

    @staticmethod
    def atom(f: Fluent) -> Formula:
        return Formula("atom", fluent=f)

    @staticmethod
    def neg(phi: Formula) -> Formula:
        return Formula("neg", left=phi)

    @staticmethod
    def conj(phi: Formula, psi: Formula) -> Formula:
        return Formula("and", left=phi, right=psi)

    @staticmethod
    def disj(phi: Formula, psi: Formula) -> Formula:
        return Formula("or", left=phi, right=psi)

    @staticmethod
    def of_lit(lit: Lit) -> Formula:
        return Formula.atom(lit.fluent) if lit.pos else Formula.neg(Formula.atom(lit.fluent))

    def evaluate(self, val: Valuation) -> bool:
        if self.kind == "top":
            return True
        if self.kind == "bot":
            return False
        if self.kind == "atom":
            assert self.fluent is not None
            return bool(val(self.fluent))
        if self.kind == "neg":
            assert self.left is not None
            return not self.left.evaluate(val)
        if self.kind == "and":
            assert self.left is not None and self.right is not None
            return self.left.evaluate(val) and self.right.evaluate(val)
        if self.kind == "or":
            assert self.left is not None and self.right is not None
            return self.left.evaluate(val) or self.right.evaluate(val)
        raise ValueError(f"Unknown Formula.kind: {self.kind!r}")

    def fluents(self) -> list[Fluent]:
        if self.kind in ("top", "bot"):
            return []
        if self.kind == "atom":
            assert self.fluent is not None
            return [self.fluent]
        if self.kind == "neg":
            assert self.left is not None
            return self.left.fluents()
        if self.kind in ("and", "or"):
            assert self.left is not None and self.right is not None
            return self.left.fluents() + self.right.fluents()
        raise ValueError(f"Unknown Formula.kind: {self.kind!r}")


@dataclass(frozen=True)
class CausalRule:
    head: Head
    body: Formula


@dataclass(frozen=True)
class Action:
    kind: str  # "ord" | "load" | "unload"
    id: int

    @staticmethod
    def ord(aid: int) -> Action:
        return Action("ord", aid)

    @staticmethod
    def load(mod: ModId) -> Action:
        return Action("load", mod)

    @staticmethod
    def unload(mod: ModId) -> Action:
        return Action("unload", mod)

    @property
    def is_reconf(self) -> bool:
        return self.kind in ("load", "unload")

    @staticmethod
    def parse(tag: str) -> Action:
        kind, raw = tag.split(":", 1)
        if kind not in ("ord", "load", "unload"):
            raise ValueError(f"Invalid action tag: {tag!r}")
        return Action(kind, int(raw))


@dataclass(frozen=True)
class StaticLaw:
    head: Head
    cond: Formula


@dataclass(frozen=True)
class DynamicLaw:
    head: Lit
    if_cond: Formula
    act: Action
    after_cond: Formula


@dataclass(frozen=True)
class NonExecLaw:
    act: Action
    cond: Formula


@dataclass(frozen=True)
class Signature:
    basic_fluents: tuple[Fluent, ...]
    defined_fluents: tuple[Fluent, ...]
    actions: tuple[Action, ...]

    @property
    def all_fluents(self) -> tuple[Fluent, ...]:
        return self.basic_fluents + self.defined_fluents

    def compatible(self, other: Signature) -> bool:
        b1, d1 = set(self.basic_fluents), set(self.defined_fluents)
        b2, d2 = set(other.basic_fluents), set(other.defined_fluents)
        return b1.isdisjoint(d2) and b2.isdisjoint(d1)


@dataclass(frozen=True)
class ActionDesc:
    sig: Signature
    static_laws: tuple[StaticLaw, ...]
    dynamic_laws: tuple[DynamicLaw, ...]
    non_exec_laws: tuple[NonExecLaw, ...]


@dataclass(frozen=True)
class TheoryModule:
    id: ModId
    desc: ActionDesc
    init_fn: Callable[[Valuation], list[list[Lit]]]


@dataclass(frozen=True)
class RATSystem:
    core: ActionDesc
    modules: tuple[ModId, ...]
    mod_of: Callable[[ModId], TheoryModule]


def val_of_true(trues: Iterable[Fluent]) -> Valuation:
    tset = frozenset(trues)
    return lambda f: f in tset


def union_desc(d1: ActionDesc, d2: ActionDesc) -> ActionDesc:
    return ActionDesc(
        sig=Signature(
            basic_fluents=d1.sig.basic_fluents + d2.sig.basic_fluents,
            defined_fluents=d1.sig.defined_fluents + d2.sig.defined_fluents,
            actions=d1.sig.actions + d2.sig.actions,
        ),
        static_laws=d1.static_laws + d2.static_laws,
        dynamic_laws=d1.dynamic_laws + d2.dynamic_laws,
        non_exec_laws=d1.non_exec_laws + d2.non_exec_laws,
    )


def active_desc(sys: RATSystem, active: Sequence[ModId]) -> ActionDesc:
    acc = sys.core
    for m in active:
        acc = union_desc(acc, sys.mod_of(m).desc)
    return acc


def reduct_has_bot(theory: Sequence[CausalRule], val: Valuation) -> bool:
    return any(r.head.kind == "bot" and r.body.evaluate(val) for r in theory)


def reduct_has_lit(theory: Sequence[CausalRule], val: Valuation, lit: Lit) -> bool:
    target = Head.of_lit(lit)
    return any(r.head == target and r.body.evaluate(val) for r in theory)


def is_ce(dom: Sequence[Fluent], theory: Sequence[CausalRule], val: Valuation) -> bool:
    if reduct_has_bot(theory, val):
        return False
    for f in dom:
        b = bool(val(f))
        if not reduct_has_lit(theory, val, Lit(f, b)):
            return False
        if reduct_has_lit(theory, val, Lit(f, not b)):
            return False
    return True


def basic_fact_rules(basics: Sequence[Fluent], val: Valuation) -> list[CausalRule]:
    return [CausalRule(Head.of_lit(Lit(f, bool(val(f)))), Formula.top()) for f in basics]


def static_rules(desc: ActionDesc) -> list[CausalRule]:
    return [CausalRule(r.head, r.cond) for r in desc.static_laws]


def state_theory_desc(desc: ActionDesc, val: Valuation) -> list[CausalRule]:
    return basic_fact_rules(desc.sig.basic_fluents, val) + static_rules(desc)


def is_admissible_desc(desc: ActionDesc, val: Valuation) -> bool:
    return is_ce(desc.sig.all_fluents, state_theory_desc(desc, val), val)


def is_blocked_desc(desc: ActionDesc, act: Action, val: Valuation) -> bool:
    return any(r.act == act and r.cond.evaluate(val) for r in desc.non_exec_laws)


def is_enabled_desc(desc: ActionDesc, act: Action, val: Valuation) -> bool:
    return (act in desc.sig.actions) and (not is_blocked_desc(desc, act, val))


def is_enabled_rat(sys: RATSystem, active: Sequence[ModId], act: Action, val: Valuation) -> bool:
    desc = active_desc(sys, active)
    if not is_enabled_desc(desc, act, val):
        return False
    if act.kind == "load":
        return act.id not in active
    if act.kind == "unload":
        return act.id in active
    return True


def next_modules(active: Sequence[ModId], act: Action) -> list[ModId]:
    out = list(active)
    if act.kind == "ord":
        return out
    if act.kind == "load":
        return out if act.id in out else out + [act.id]
    if act.kind == "unload":
        return [m for m in out if m != act.id]
    raise ValueError(f"Unknown action kind: {act.kind!r}")


def new_modules(active: Sequence[ModId], next_active: Sequence[ModId]) -> list[ModId]:
    aset = set(active)
    return [m for m in next_active if m not in aset]


def combined_init(
    sys: RATSystem, active: Sequence[ModId], next_active: Sequence[ModId], val: Valuation
) -> list[list[Lit]]:
    acc: list[list[Lit]] = [[]]
    for m in new_modules(active, next_active):
        ys = sys.mod_of(m).init_fn(val)
        acc = [x + y for x in acc for y in ys]
    return acc


def target_applicable(desc_next: ActionDesc, law: DynamicLaw) -> bool:
    return (law.head.fluent in desc_next.sig.basic_fluents) and all(
        f in desc_next.sig.all_fluents for f in law.if_cond.fluents()
    )


def dynamic_rules_rat(
    desc: ActionDesc, desc_next: ActionDesc, val: Valuation, act: Action
) -> list[CausalRule]:
    return [
        CausalRule(Head.of_lit(r.head), r.if_cond)
        for r in desc.dynamic_laws
        if r.act == act and r.after_cond.evaluate(val) and target_applicable(desc_next, r)
    ]


def inertia_rules_rat(desc: ActionDesc, desc_next: ActionDesc, val: Valuation) -> list[CausalRule]:
    next_basics = set(desc_next.sig.basic_fluents)
    return [
        CausalRule(Head.of_lit(Lit(f, bool(val(f)))), Formula.of_lit(Lit(f, bool(val(f)))))
        for f in desc.sig.basic_fluents
        if f in next_basics
    ]


def init_rules(init_y: Sequence[Lit]) -> list[CausalRule]:
    return [CausalRule(Head.of_lit(lit), Formula.top()) for lit in init_y]


def single_step_theory(
    sys: RATSystem,
    active: Sequence[ModId],
    val: Valuation,
    act: Action,
    next_active: Sequence[ModId],
    init_y: Sequence[Lit],
) -> list[CausalRule]:
    desc = active_desc(sys, active)
    desc_next = active_desc(sys, next_active)
    return (
        static_rules(desc_next)
        + dynamic_rules_rat(desc, desc_next, val, act)
        + inertia_rules_rat(desc, desc_next, val)
        + init_rules(init_y)
    )


def rat_step_bool(
    sys: RATSystem,
    active: Sequence[ModId],
    val: Valuation,
    act: Action,
    next_active: Sequence[ModId],
    next_val: Valuation,
    init_y: Sequence[Lit],
) -> bool:
    desc = active_desc(sys, active)
    desc_next = active_desc(sys, next_active)
    if not is_admissible_desc(desc, val):
        return False
    if not is_admissible_desc(desc_next, next_val):
        return False
    if not is_enabled_rat(sys, active, act, val):
        return False
    if list(next_active) != next_modules(active, act):
        return False
    if list(init_y) not in combined_init(sys, active, next_active, val):
        return False
    theory = single_step_theory(sys, active, val, act, next_active, init_y)
    return is_ce(desc_next.sig.all_fluents, theory, next_val)


def eval_acyclic_step(
    sys: RATSystem,
    active: Sequence[ModId],
    val: Valuation,
    act: Action,
    next_active: Sequence[ModId],
    init_y: Sequence[Lit],
    ord_fluents: Sequence[Fluent],
) -> Valuation | None:
    desc = active_desc(sys, active)
    desc_next = active_desc(sys, next_active)
    rules = static_rules(desc_next) + dynamic_rules_rat(desc, desc_next, val, act)
    retained_basic = [f for f in desc.sig.basic_fluents if f in desc_next.sig.basic_fluents]
    state: dict[Fluent, bool] = {}

    def cur_val(x: Fluent) -> bool:
        return state.get(x, False)

    for f in ord_fluents:
        pos_init = Lit(f, True) in init_y
        neg_init = Lit(f, False) in init_y
        pos_rule = reduct_has_lit(rules, cur_val, Lit(f, True))
        neg_rule = reduct_has_lit(rules, cur_val, Lit(f, False))
        pos_force = pos_init or pos_rule
        neg_force = neg_init or neg_rule
        if pos_force and neg_force:
            return None
        if pos_force:
            state[f] = True
        elif neg_force:
            state[f] = False
        elif f in retained_basic:
            state[f] = bool(val(f))
        else:
            return None

    if reduct_has_bot(rules, cur_val):
        return None
    frozen = dict(state)
    return lambda x: frozen.get(x, False)


def ext_m(
    mod_desc: ActionDesc, q_ord: Sequence[Fluent], base_val: Valuation, init_y: Sequence[Lit]
) -> Valuation:
    state: dict[Fluent, bool] = {}

    def cur(f: Fluent) -> bool:
        if f in state:
            return state[f]
        return bool(base_val(f))

    for lit in init_y:
        state[lit.fluent] = lit.pos
    st_rules = static_rules(mod_desc)
    for f in q_ord:
        state[f] = reduct_has_lit(st_rules, cur, Lit(f, True))
    frozen = dict(state)
    return lambda x: frozen[x] if x in frozen else bool(base_val(x))


def ambient_fluents(sys: RATSystem) -> list[Fluent]:
    out = list(sys.core.sig.all_fluents)
    for m in sys.modules:
        out.extend(sys.mod_of(m).desc.sig.all_fluents)
    return out


def vis_fluent(sys: RATSystem, active_set: set[ModId], f: Fluent) -> bool:
    if f in sys.core.sig.all_fluents:
        return True
    return any((m in active_set) and (f in sys.mod_of(m).desc.sig.all_fluents) for m in sys.modules)


def vis_basic(sys: RATSystem, active_set: set[ModId], f: Fluent) -> bool:
    if f in sys.core.sig.basic_fluents:
        return True
    return any((m in active_set) and (f in sys.mod_of(m).desc.sig.basic_fluents) for m in sys.modules)


def vis_action(sys: RATSystem, active_set: set[ModId], act: Action) -> bool:
    if act in sys.core.sig.actions:
        return True
    return any((m in active_set) and (act in sys.mod_of(m).desc.sig.actions) for m in sys.modules)


def vis_formula(sys: RATSystem, active_set: set[ModId], phi: Formula) -> bool:
    return all(vis_fluent(sys, active_set, f) for f in phi.fluents())


def gamma_step_fluent_rules(
    sys: RATSystem,
    act_t: Sequence[ModId],
    fl_t: Valuation,
    act: Action,
    act_next: Sequence[ModId],
    init_y: Sequence[Lit],
) -> list[CausalRule]:
    set_t = set(act_t)
    set_next = set(act_next)
    amb = ambient_fluents(sys)
    amb_basic = list(sys.core.sig.basic_fluents) + [
        f for m in sys.modules for f in sys.mod_of(m).desc.sig.basic_fluents
    ]
    rules: list[CausalRule] = []
    # Absent-fluent grounding rules: ¬f^(t+1) ⇐ ¬vis(f)^(t+1)
    for f in amb:
        body = Formula.top() if not vis_fluent(sys, set_next, f) else Formula.bot()
        rules.append(CausalRule(Head.of_lit(Lit(f, False)), body))
    # Static laws (core + modules guarded by act_next)
    for r in sys.core.static_laws:
        rules.append(CausalRule(r.head, r.cond))
    for m in sys.modules:
        for r in sys.mod_of(m).desc.static_laws:
            rules.append(CausalRule(r.head, r.cond if m in set_next else Formula.bot()))
    # Dynamic laws (core + modules guarded by act_t, after_cond, and target visibility)
    for r in sys.core.dynamic_laws:
        ok = (
            r.act == act
            and r.after_cond.evaluate(fl_t)
            and vis_formula(sys, set_next, r.if_cond)
            and vis_basic(sys, set_next, r.head.fluent)
        )
        rules.append(CausalRule(Head.of_lit(r.head), r.if_cond if ok else Formula.bot()))
    for m in sys.modules:
        for r in sys.mod_of(m).desc.dynamic_laws:
            ok = (
                (m in set_t)
                and r.act == act
                and r.after_cond.evaluate(fl_t)
                and vis_formula(sys, set_next, r.if_cond)
                and vis_basic(sys, set_next, r.head.fluent)
            )
            rules.append(CausalRule(Head.of_lit(r.head), r.if_cond if ok else Formula.bot()))
    # Visibility-guarded inertia for retained basic fluents
    for f in amb_basic:
        retained = vis_basic(sys, set_t, f) and vis_basic(sys, set_next, f)
        lit = Lit(f, bool(fl_t(f)))
        rules.append(CausalRule(Head.of_lit(lit), Formula.of_lit(lit) if retained else Formula.bot()))
    # Initializer literals
    for lit in init_y:
        rules.append(CausalRule(Head.of_lit(lit), Formula.top()))
    return rules


# ---------------------------------------------------------------------------
# Polynomial-Time Extension & Commutativity Checker (`check_rat_extension`)
# ---------------------------------------------------------------------------


def check_well_formed_desc(desc: ActionDesc) -> bool:
    bset = set(desc.sig.basic_fluents)
    dset = set(desc.sig.defined_fluents)
    aset = set(desc.sig.all_fluents)
    acts = set(desc.sig.actions)
    if not bset.isdisjoint(dset):
        return False
    for r in desc.static_laws:
        if r.head.kind == "lit" and (r.head.lit is None or r.head.lit.fluent not in aset):
            return False
        if not all(f in aset for f in r.cond.fluents()):
            return False
    for r in desc.dynamic_laws:
        if r.act not in acts or r.head.fluent not in bset:
            return False
        if not all(f in aset for f in r.if_cond.fluents()):
            return False
        if not all(f in aset for f in r.after_cond.fluents()):
            return False
    for r in desc.non_exec_laws:
        if r.act not in acts:
            return False
        if not all(f in aset for f in r.cond.fluents()):
            return False
    return True


def check_no_basic_static_heads(desc: ActionDesc) -> bool:
    bset = set(desc.sig.basic_fluents)
    return all(r.head.kind == "bot" or (r.head.lit is not None and r.head.lit.fluent not in bset) for r in desc.static_laws)


def check_complete_lit_list(dom: Sequence[Fluent], init_y: Sequence[Lit]) -> bool:
    dom_set = set(dom)
    if not all(lit.fluent in dom_set for lit in init_y):
        return False
    y_set = set(init_y)
    for f in dom:
        has_t = Lit(f, True) in y_set
        has_f = Lit(f, False) in y_set
        if has_t == has_f:
            return False
    return True


def check_stratified_order(
    laws: Sequence[StaticLaw], base_allowed: Iterable[Fluent], q_ord: Sequence[Fluent]
) -> bool:
    allowed = set(base_allowed)
    for q in q_ord:
        for r in laws:
            if r.head.kind == "bot" or r.head.lit is None:
                return False
            if r.head.lit.fluent == q and not all(f in allowed for f in r.cond.fluents()):
                return False
        allowed.add(q)
    return True


def check_static_acyclic(desc: ActionDesc) -> bool:
    remaining = list(dict.fromkeys(desc.sig.all_fluents))
    resolved: set[Fluent] = set()
    while remaining:
        ready = [
            f
            for f in remaining
            if all(
                all(dep in resolved for dep in r.cond.fluents())
                for r in desc.static_laws
                if r.head.kind == "lit" and r.head.lit is not None and r.head.lit.fluent == f
            )
        ]
        if not ready:
            return False
        resolved.update(ready)
        ready_set = set(ready)
        remaining = [f for f in remaining if f not in ready_set]
    return True


def check_independent_ext(
    sys: RATSystem, active: Sequence[ModId], mod_id: ModId, s_ref: Valuation
) -> bool:
    dk = active_desc(sys, active)
    mod = sys.mod_of(mod_id)
    if mod_id in active:
        return False
    if not (check_well_formed_desc(dk) and check_well_formed_desc(mod.desc)):
        return False
    if not check_static_acyclic(mod.desc):
        return False
    if not set(mod.desc.sig.all_fluents).isdisjoint(dk.sig.all_fluents):
        return False
    if not set(mod.desc.sig.actions).isdisjoint(dk.sig.actions):
        return False
    if any(r.act == Action.load(mod_id) for r in dk.dynamic_laws):
        return False
    inits = mod.init_fn(s_ref)
    return len(inits) > 0 and all(
        check_complete_lit_list(mod.desc.sig.basic_fluents, y) for y in inits
    )


def check_read_only_ext(
    sys: RATSystem,
    active: Sequence[ModId],
    mod_id: ModId,
    q_ord: Sequence[Fluent],
    s_ref: Valuation,
) -> bool:
    dk = active_desc(sys, active)
    mod = sys.mod_of(mod_id)
    f0 = set(dk.sig.all_fluents)
    priv_b = [f for f in mod.desc.sig.basic_fluents if f not in f0]
    priv_d = [f for f in mod.desc.sig.defined_fluents if f not in f0]
    if mod_id in active:
        return False
    if not (check_well_formed_desc(dk) and check_well_formed_desc(mod.desc)):
        return False
    if not dk.sig.compatible(mod.desc.sig):
        return False
    if len(q_ord) != len(set(q_ord)) or set(q_ord) != set(priv_d):
        return False
    if not all(
        r.head.kind == "lit" and r.head.lit is not None and r.head.lit.fluent in priv_d
        for r in mod.desc.static_laws
    ):
        return False
    if not check_stratified_order(mod.desc.static_laws, list(dk.sig.all_fluents) + priv_b, q_ord):
        return False
    if not all(r.head.fluent in priv_b for r in mod.desc.dynamic_laws):
        return False
    dk_acts = set(dk.sig.actions)
    for r in mod.desc.dynamic_laws:
        if r.act in dk_acts and not r.act.is_reconf and r.if_cond != Formula.top():
            return False
    for r in mod.desc.non_exec_laws:
        if r.act.kind == "ord" and r.act in dk_acts:
            return False
    inits = mod.init_fn(s_ref)
    return len(inits) > 0 and all(check_complete_lit_list(priv_b, y) for y in inits)


def check_joint_commutativity(
    sys: RATSystem, active: Sequence[ModId], mod_m: ModId, mod_n: ModId, s_ref: Valuation
) -> bool:
    if mod_m == mod_n:
        return False
    dk = active_desc(sys, active)
    m_desc = sys.mod_of(mod_m).desc
    n_desc = sys.mod_of(mod_n).desc
    return (
        check_independent_ext(sys, active, mod_m, s_ref)
        and check_independent_ext(sys, active, mod_n, s_ref)
        and set(m_desc.sig.all_fluents).isdisjoint(n_desc.sig.all_fluents)
        and set(m_desc.sig.actions).isdisjoint(n_desc.sig.actions)
        and check_no_basic_static_heads(dk)
        and check_no_basic_static_heads(m_desc)
        and check_no_basic_static_heads(n_desc)
    )


def check_rat_extension(
    sys: RATSystem,
    active: Sequence[ModId],
    mod_id: ModId,
    q_ord: Sequence[Fluent],
    s_ref: Valuation,
) -> str:
    if check_independent_ext(sys, active, mod_id, s_ref):
        return "independent"
    if check_read_only_ext(sys, active, mod_id, q_ord, s_ref):
        return "read_only"
    return "rejected"


# ---------------------------------------------------------------------------
# Reference Finite Systems (Matching `lean/ActionCert/` Models 1:1)
# ---------------------------------------------------------------------------


def build_cyclic_static_desc() -> ActionDesc:
    return ActionDesc(
        sig=Signature(basic_fluents=(), defined_fluents=(0, 1), actions=()),
        static_laws=(
            StaticLaw(Head.of_lit(Lit(0, True)), Formula.atom(1)),
            StaticLaw(Head.of_lit(Lit(0, False)), Formula.neg(Formula.atom(1))),
            StaticLaw(Head.of_lit(Lit(1, True)), Formula.atom(0)),
            StaticLaw(Head.of_lit(Lit(1, False)), Formula.neg(Formula.atom(0))),
        ),
        dynamic_laws=(),
        non_exec_laws=(),
    )


def build_sec53_system() -> RATSystem:
    mod0 = TheoryModule(
        id=0,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0,), defined_fluents=(), actions=()),
            static_laws=(StaticLaw(Head.bot(), Formula.atom(0)),),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(basic_fluents=(0,), defined_fluents=(), actions=(Action.load(0), Action.unload(0))),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        modules=(0,),
        mod_of=lambda _: mod0,
    )


def build_t4_blocking_system() -> RATSystem:
    mod0 = TheoryModule(
        id=0,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0, 1), defined_fluents=(2,), actions=(Action.ord(0),)),
            static_laws=(
                StaticLaw(Head.of_lit(Lit(2, True)), Formula.conj(Formula.atom(1), Formula.neg(Formula.atom(0)))),
                StaticLaw(Head.of_lit(Lit(2, False)), Formula.disj(Formula.neg(Formula.atom(1)), Formula.atom(0))),
            ),
            dynamic_laws=(),
            non_exec_laws=(NonExecLaw(Action.ord(0), Formula.atom(1)),),
        ),
        init_fn=lambda _: [[Lit(1, True)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(basic_fluents=(0,), defined_fluents=(), actions=(Action.ord(0), Action.load(0), Action.unload(0))),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(0, True), Formula.top(), Action.ord(0), Formula.top()),),
            non_exec_laws=(),
        ),
        modules=(0,),
        mod_of=lambda _: mod0,
    )


def build_t5_witness_a_system() -> RATSystem:
    mod0 = TheoryModule(
        id=0,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0,), defined_fluents=(), actions=()),
            static_laws=(StaticLaw(Head.of_lit(Lit(0, True)), Formula.atom(0)),),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[Lit(0, False)]],
    )
    mod1 = TheoryModule(
        id=1,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(1,), defined_fluents=(), actions=()),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[Lit(1, False)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(
                basic_fluents=(),
                defined_fluents=(),
                actions=(Action.load(0), Action.unload(0), Action.load(1), Action.unload(1)),
            ),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        modules=(0, 1),
        mod_of=lambda mid: mod0 if mid == 0 else mod1,
    )


def build_t5_witness_b_system() -> RATSystem:
    mod0 = TheoryModule(
        id=0,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0,), defined_fluents=(), actions=(Action.ord(0),)),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(0, True), Formula.top(), Action.ord(0), Formula.top()),),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[Lit(0, False)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(basic_fluents=(), defined_fluents=(), actions=(Action.load(0), Action.unload(0))),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        modules=(0,),
        mod_of=lambda _: mod0,
    )


def build_deepseek_system() -> RATSystem:
    contents = tuple(range(7))
    ds_policy_mod = 1
    ds_seen, ds_fresh = 7, 8
    ds_read, ds_edit0 = Action.ord(0), Action.ord(1)
    writes = tuple(Action.ord(10 + k) for k in contents)
    exts = tuple(Action.ord(20 + k) for k in contents)

    mutex = tuple(
        StaticLaw(Head.bot(), Formula.conj(Formula.atom(i), Formula.atom(j)))
        for i in contents
        for j in contents
        if i < j
    )
    at_least_one = StaticLaw(
        Head.bot(),
        Formula.conj(
            Formula.neg(Formula.atom(0)),
            Formula.conj(
                Formula.neg(Formula.atom(1)),
                Formula.conj(
                    Formula.neg(Formula.atom(2)),
                    Formula.conj(
                        Formula.neg(Formula.atom(3)),
                        Formula.conj(
                            Formula.neg(Formula.atom(4)),
                            Formula.conj(Formula.neg(Formula.atom(5)), Formula.neg(Formula.atom(6))),
                        ),
                    ),
                ),
            ),
        ),
    )

    def set_only(act: Action, target: int) -> list[DynamicLaw]:
        return [DynamicLaw(Lit(j, j == target), Formula.top(), act, Formula.top()) for j in contents]

    core_dyn = [
        DynamicLaw(Lit(1, True), Formula.top(), ds_edit0, Formula.atom(0)),
        DynamicLaw(Lit(0, False), Formula.top(), ds_edit0, Formula.atom(0)),
    ]
    for k in contents:
        core_dyn.extend(set_only(writes[k], k))
    for k in contents:
        core_dyn.extend(set_only(exts[k], k))

    mut_acts = (ds_edit0,) + writes
    file_acts = (ds_read,) + mut_acts
    pol_dyn: list[DynamicLaw] = []
    for a in file_acts:
        pol_dyn.append(DynamicLaw(Lit(ds_seen, True), Formula.top(), a, Formula.top()))
        pol_dyn.append(DynamicLaw(Lit(ds_fresh, True), Formula.top(), a, Formula.top()))
    for a in exts:
        pol_dyn.append(DynamicLaw(Lit(ds_fresh, False), Formula.top(), a, Formula.top()))
    pol_nonexec = tuple(
        NonExecLaw(a, Formula.disj(Formula.neg(Formula.atom(ds_seen)), Formula.neg(Formula.atom(ds_fresh))))
        for a in mut_acts
    )
    policy_mod = TheoryModule(
        id=ds_policy_mod,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(ds_seen, ds_fresh), defined_fluents=(), actions=file_acts + exts),
            static_laws=(),
            dynamic_laws=tuple(pol_dyn),
            non_exec_laws=pol_nonexec,
        ),
        init_fn=lambda _: [[Lit(ds_seen, False), Lit(ds_fresh, False)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(
                basic_fluents=contents,
                defined_fluents=(),
                actions=(ds_read, ds_edit0, Action.load(ds_policy_mod), Action.unload(ds_policy_mod))
                + writes
                + exts,
            ),
            static_laws=(at_least_one,) + mutex,
            dynamic_laws=tuple(core_dyn),
            non_exec_laws=(NonExecLaw(ds_edit0, Formula.neg(Formula.atom(0))),),
        ),
        modules=(ds_policy_mod,),
        mod_of=lambda _: policy_mod,
    )


def build_pi_echo_system() -> RATSystem:
    mod = TheoryModule(
        id=1,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0, 1), defined_fluents=(), actions=(Action.ord(0), Action.ord(1), Action.ord(2))),
            static_laws=(),
            dynamic_laws=(
                DynamicLaw(Lit(1, True), Formula.top(), Action.ord(0), Formula.top()),
                DynamicLaw(Lit(0, False), Formula.top(), Action.ord(1), Formula.top()),
                DynamicLaw(Lit(0, True), Formula.top(), Action.ord(2), Formula.top()),
            ),
            non_exec_laws=(NonExecLaw(Action.ord(0), Formula.neg(Formula.atom(0))),),
        ),
        init_fn=lambda _: [[Lit(0, True), Lit(1, False)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(basic_fluents=(), defined_fluents=(), actions=(Action.load(1), Action.unload(1))),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        modules=(1,),
        mod_of=lambda _: mod,
    )


def build_pi_plan_system() -> RATSystem:
    mod = TheoryModule(
        id=1,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(1,), defined_fluents=(), actions=(Action.ord(0), Action.ord(1))),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(1, False), Formula.top(), Action.ord(1), Formula.top()),),
            non_exec_laws=(NonExecLaw(Action.ord(0), Formula.atom(1)),),
        ),
        init_fn=lambda _: [[Lit(1, True)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(basic_fluents=(0,), defined_fluents=(), actions=(Action.ord(0), Action.load(1), Action.unload(1))),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(0, True), Formula.top(), Action.ord(0), Formula.top()),),
            non_exec_laws=(),
        ),
        modules=(1,),
        mod_of=lambda _: mod,
    )


def build_pi_search_system() -> RATSystem:
    mod = TheoryModule(
        id=1,
        desc=ActionDesc(
            sig=Signature(
                basic_fluents=(0, 1),
                defined_fluents=(),
                actions=(Action.ord(0), Action.ord(1), Action.ord(2), Action.ord(3)),
            ),
            static_laws=(),
            dynamic_laws=(
                DynamicLaw(Lit(1, True), Formula.top(), Action.ord(0), Formula.top()),
                DynamicLaw(Lit(1, True), Formula.top(), Action.ord(1), Formula.top()),
                DynamicLaw(Lit(1, True), Formula.top(), Action.ord(2), Formula.top()),
                DynamicLaw(Lit(0, True), Formula.top(), Action.ord(3), Formula.top()),
            ),
            non_exec_laws=(NonExecLaw(Action.ord(0), Formula.neg(Formula.atom(0))),),
        ),
        init_fn=lambda _: [[Lit(0, False), Lit(1, False)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(basic_fluents=(), defined_fluents=(), actions=(Action.load(1), Action.unload(1))),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(),
        ),
        modules=(1,),
        mod_of=lambda _: mod,
    )


def build_openhands_system() -> RATSystem:
    extra = TheoryModule(
        id=1,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(2,), defined_fluents=(), actions=(Action.ord(2),)),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(2, True), Formula.top(), Action.ord(2), Formula.top()),),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[Lit(2, False)]],
    )
    return RATSystem(
        core=ActionDesc(
            sig=Signature(
                basic_fluents=(0, 1),
                defined_fluents=(),
                actions=(Action.ord(0), Action.ord(1), Action.load(1), Action.unload(1)),
            ),
            static_laws=(),
            dynamic_laws=(
                DynamicLaw(Lit(0, True), Formula.top(), Action.ord(0), Formula.top()),
                DynamicLaw(Lit(1, True), Formula.top(), Action.ord(1), Formula.atom(0)),
            ),
            non_exec_laws=(NonExecLaw(Action.ord(1), Formula.neg(Formula.atom(0))),),
        ),
        modules=(1,),
        mod_of=lambda _: extra,
    )


def build_harness2_system() -> RATSystem:
    skill_ro = TheoryModule(
        id=1,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0, 3), defined_fluents=(4,), actions=(Action.ord(10),)),
            static_laws=(
                StaticLaw(Head.of_lit(Lit(4, True)), Formula.conj(Formula.atom(3), Formula.neg(Formula.atom(0)))),
                StaticLaw(Head.of_lit(Lit(4, False)), Formula.disj(Formula.neg(Formula.atom(3)), Formula.atom(0))),
            ),
            dynamic_laws=(DynamicLaw(Lit(3, True), Formula.top(), Action.ord(10), Formula.top()),),
            non_exec_laws=(NonExecLaw(Action.ord(10), Formula.neg(Formula.atom(4))),),
        ),
        init_fn=lambda _: [[Lit(3, True)]],
    )
    audit_indep = TheoryModule(
        id=2,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(5,), defined_fluents=(), actions=(Action.ord(11),)),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(5, True), Formula.top(), Action.ord(11), Formula.top()),),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[Lit(5, False)]],
    )
    cache_indep = TheoryModule(
        id=3,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(6,), defined_fluents=(), actions=(Action.ord(12),)),
            static_laws=(),
            dynamic_laws=(DynamicLaw(Lit(6, True), Formula.top(), Action.ord(12), Formula.top()),),
            non_exec_laws=(),
        ),
        init_fn=lambda _: [[Lit(6, False)]],
    )
    policy_adv = TheoryModule(
        id=4,
        desc=ActionDesc(
            sig=Signature(basic_fluents=(0, 7), defined_fluents=(), actions=(Action.ord(1),)),
            static_laws=(),
            dynamic_laws=(),
            non_exec_laws=(NonExecLaw(Action.ord(1), Formula.atom(0)),),
        ),
        init_fn=lambda _: [[Lit(7, True)]],
    )
    mods = {1: skill_ro, 2: audit_indep, 3: cache_indep, 4: policy_adv}
    return RATSystem(
        core=ActionDesc(
            sig=Signature(
                basic_fluents=(0, 1, 2),
                defined_fluents=(),
                actions=(
                    Action.ord(0),
                    Action.ord(1),
                    Action.load(1),
                    Action.unload(1),
                    Action.load(2),
                    Action.unload(2),
                    Action.load(3),
                    Action.unload(3),
                    Action.load(4),
                    Action.unload(4),
                ),
            ),
            static_laws=(),
            dynamic_laws=(
                DynamicLaw(Lit(1, False), Formula.top(), Action.ord(0), Formula.top()),
                DynamicLaw(Lit(2, True), Formula.top(), Action.ord(1), Formula.top()),
            ),
            non_exec_laws=(NonExecLaw(Action.ord(1), Formula.atom(1)),),
        ),
        modules=(1, 2, 3, 4),
        mod_of=lambda mid: mods.get(mid, policy_adv),
    )


SYSTEM_REGISTRY: dict[str, RATSystem] = {
    "deepseek": build_deepseek_system(),
    "pi_echo": build_pi_echo_system(),
    "pi_plan": build_pi_plan_system(),
    "pi_search": build_pi_search_system(),
    "openhands": build_openhands_system(),
    "harness2": build_harness2_system(),
    "sec53": build_sec53_system(),
    "t4block": build_t4_blocking_system(),
    "t5witA": build_t5_witness_a_system(),
    "t5witB": build_t5_witness_b_system(),
}
