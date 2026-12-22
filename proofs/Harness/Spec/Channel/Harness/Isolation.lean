import Harness.Spec.Channel.Harness.Frames

/-!
A handle names a logical endpoint, not a recyclable kernel table index. The update
semantics overapproximate the syscall gate: any slot may discard or alias its own
descriptors, even when the actual gate would forbid the call.
-/
set_option autoImplicit false
namespace JobChannel.Harness.Isolation

inductive Flow where
  | request | reply | command | result | outbound | inbound | launch
  deriving Repr, DecidableEq

inductive End where
  | read (flow : Flow)
  | write (flow : Flow)
  deriving Repr, DecidableEq

def End.owner : End → Option Nat
  | .read .outbound | .write .inbound => some 0
  | .read .command | .write .result => some 1
  | .write .request | .read .reply | .write .command | .read .result => some 2
  | .read .request | .write .reply | .read .inbound | .write .outbound | .read .launch => some 3
  | .write .launch => none

def End.fd : End → Nat
  | .read .launch => 4
  | .read .result | .read .inbound => 2
  | .read _ => 0
  | .write .command | .write .outbound => 3
  | .write _ => 1

def initialEnd : Nat → Nat → Option End
  | 0, 0 => some (.read .outbound)
  | 0, 1 => some (.write .inbound)
  | 1, 0 => some (.read .command)
  | 1, 1 => some (.write .result)
  | 2, 0 => some (.read .reply)
  | 2, 1 => some (.write .request)
  | 2, 2 => some (.read .result)
  | 2, 3 => some (.write .command)
  | 3, 0 => some (.read .request)
  | 3, 1 => some (.write .reply)
  | 3, 2 => some (.read .inbound)
  | 3, 3 => some (.write .outbound)
  | 3, 4 => some (.read .launch)
  | _, _ => none

theorem boot_table (s fd : Nat) (e : End) :
    initialEnd s fd = some e ↔ e.owner = some s ∧ e.fd = fd := by
  constructor
  · intro h
    unfold initialEnd at h
    split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · rintro ⟨own, rfl⟩
    cases e with
    | read f | write f =>
      cases f <;> simp [End.owner] at own <;> subst s <;> rfl

structure Handle where
  endpoint : Option End
  kernel : Bool
  cloexec : Bool
  deriving Repr, DecidableEq

abbrev Fds := Nat → Option Handle
abbrev Table := Nat → Fds

def initial : Table := fun slot fd =>
  (initialEnd slot fd).map fun e => ⟨some e, true, false⟩

def Fit (s : Nat) (h : Option Handle) : Prop :=
  ∀ d, h = some d → ∀ e, d.endpoint = some e → d.kernel = true ∧ e.owner = some s

def Safe (d : Table) : Prop := ∀ s fd, Fit s (d s fd)

theorem initial_safe : Safe initial := by
  intro s fd d h e cap
  obtain ⟨x, he, rfl⟩ := Option.map_eq_some_iff.mp h
  cases cap
  exact ⟨rfl, ((boot_table _ _ _).mp he).1⟩

def update (d : Table) (s fd : Nat) (h : Option Handle) : Table :=
  fun r k => if r = s ∧ k = fd then h else d r k

def replace (d : Table) (s : Nat) (f : Fds) : Table :=
  fun r => if r = s then f else d r

inductive Operation where
  | allocate (slot fd : Nat) (cloexec : Bool)
  | dup (slot src dst : Nat) (cloexec : Bool)
  | flag (slot fd : Nat) (cloexec : Bool)
  | close (slot fd : Nat)
  | fork (parent childIndex : Nat)
  | exec (slot : Nat)
  | exit (slot : Nat)
  deriving Repr, DecidableEq

def keep (h : Option Handle) (exec : Bool) : Option Handle :=
  h.bind fun d => if d.kernel || (exec && d.cloexec) then none else some d

def step (d : Table) : Operation → Table
  | .allocate s fd c => update d s fd (some ⟨none, false, c⟩)
  | .dup s fromFd toFd c => update d s toFd ((d s fromFd).map fun h => {h with cloexec := c})
  | .flag s fd c => update d s fd ((d s fd).map fun h => {h with cloexec := c})
  | .close s fd => update d s fd none
  | .fork s i => replace d (4+i) fun k => keep (d s k) false
  | .exec s => replace d s fun k => keep (d s k) true
  | .exit s => replace d s fun _ => none

def table (ops : List Operation) : Table := ops.foldl step initial

private theorem update_safe {d : Table} (hd : Safe d) {s fd : Nat} {v : Option Handle}
    (hv : Fit s v) : Safe (update d s fd v) := by
  intro r k
  unfold update
  split
  · rename_i h
    exact h.1.symm ▸ hv
  · exact hd _ _

private theorem replace_safe {d : Table} (hd : Safe d) {s : Nat} {f : Fds}
    (hf : ∀ k, Fit s (f k)) : Safe (replace d s f) := by
  intro r k
  simp only [replace]
  split
  · subst r; exact hf _
  · exact hd _ _

private theorem change_flag {s : Nat} {h : Option Handle} (ok : Fit s h) (c : Bool) :
    Fit s (h.map fun x => {x with cloexec := c}) := by
  intro d he e cap
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ok _ hx e cap

theorem noninheritance {s : Nat} {h : Option Handle} (ok : Fit s h)
    (onExec : Bool) (d : Handle) (survives : keep h onExec = some d) :
    d.endpoint = none := by
  obtain ⟨x, hx, hx'⟩ := Option.bind_eq_some_iff.mp survives
  split at hx'
  · contradiction
  · rename_i allowed
    cases hx'
    cases cap : d.endpoint with
    | none => rfl
    | some e => simp [(ok _ hx _ cap).1] at allowed

private theorem kept_safe {s r : Nat} {h : Option Handle} (ok : Fit s h) (c : Bool) :
    Fit r (keep h c) := by
  intro d hp e cap
  rw [noninheritance ok c d hp] at cap
  contradiction

theorem Safe.step {d : Table} (h : Safe d) (op : Operation) : Safe (step d op) := by
  cases op with
  | allocate => apply update_safe h; simp [Fit]
  | dup | flag => exact update_safe h (change_flag (h _ _) _)
  | close => apply update_safe h; simp [Fit]
  | fork | exec => exact replace_safe h fun _ => kept_safe (h _ _) _
  | exit => apply replace_safe h; simp [Fit]

theorem lifetime (ops : List Operation) : Safe (table ops) := by
  unfold table
  have aux (xs : List Operation) (d : Table) (h : Safe d) : Safe (xs.foldl step d) := by
    induction xs generalizing d with
    | nil => exact h
    | cons x xs ih => exact ih _ (h.step x)
  exact aux ops _ initial_safe

def Holds (d : Table) (s : Nat) (e : End) : Prop :=
  ∃ fd h, d s fd = some h ∧ h.endpoint = some e

theorem only_owner (ops : List Operation) {s : Nat} {e : End} (h : Holds (table ops) s e) :
    e.owner = some s := by
  obtain ⟨fd, x, hx, he⟩ := h
  exact (lifetime ops s fd _ hx _ he).2

theorem children_excluded (ops : List Operation) (s : Nat) (child : 4 ≤ s) (e : End) :
    ¬ Holds (table ops) s e := by
  intro h
  have own := only_owner ops h
  cases e with
  | read f | write f => cases f <;> simp [End.owner] at own <;> omega

theorem only_sealed_pipes (ops : List Operation) (e : End) (h : Holds (table ops) 0 e) :
    e = .read .outbound ∨ e = .write .inbound := by
  have own := only_owner ops h
  cases e with
  | read f | write f => cases f <;> simp_all [End.owner]

/-- Numeric gate on system calls in the kernel. Ordinary permission and argument checks
follow this gate. -/
def gate (slot nr fd n : Nat) : Bool := decide (
  nr < 37 ∧ slot < 16 ∧ (nr = 25 ∨
  ((slot = 1 ∨ 4 ≤ slot) ∧ nr < 33 ∧ (nr ≠ 23 ∨ 4 ≤ slot)) ∨
  (slot = 0 ∧ 32 ≤ nr) ∨
  ((slot = 0 ∨ slot = 2 ∨ slot = 3) ∧ 0 < n ∧ n ≤ 4096 ∧
    ((nr = 0 ∧ (fd = 0 ∨ (slot ≠ 0 ∧ fd = 2) ∨ (slot = 3 ∧ fd = 4))) ∨
     (nr = 1 ∧ (fd = 1 ∨ (slot ≠ 0 ∧ fd = 3)))))))

theorem network_authority (s n fd size : Nat) (net : n = 34 ∨ n = 35) :
    gate s n fd size = true ↔ s = 0 := by
  unfold gate
  rw [decide_eq_true_eq]
  omega

theorem api_token_only_service (s dst size : Nat) : gate s 36 dst size = true ↔ s = 0 := by
  unfold gate
  rw [decide_eq_true_eq]
  omega

theorem random_stream_only_net (s fd size : Nat) : gate s 33 fd size = true ↔ s = 0 := by
  unfold gate
  rw [decide_eq_true_eq]
  omega

theorem core_abi (n fd size : Nat) :
    gate 2 n fd size = true ↔ n = 25 ∨ (0 < size ∧ size ≤ 4096 ∧
      ((n = 0 ∧ (fd = 0 ∨ fd = 2)) ∨ (n = 1 ∧ (fd = 1 ∨ fd = 3)))) := by
  unfold gate
  rw [decide_eq_true_eq]
  omega

theorem broker_abi (n fd size : Nat) :
    gate 3 n fd size = true ↔ n = 25 ∨ (0 < size ∧ size ≤ 4096 ∧
      ((n = 0 ∧ (fd = 0 ∨ fd = 2 ∨ fd = 4)) ∨ (n = 1 ∧ (fd = 1 ∨ fd = 3)))) := by
  unfold gate
  rw [decide_eq_true_eq]
  omega

theorem no_raw_bypass (ops : List Operation) {s fd size : Nat} (tx : gate s 34 fd size = true)
    {e : End} (h : Holds (table ops) s e) :
    e = .read .outbound ∨ e = .write .inbound := by
  have eq := (network_authority _ _ _ _ (Or.inl rfl)).mp tx
  subst s
  exact only_sealed_pipes ops e h

end JobChannel.Harness.Isolation
