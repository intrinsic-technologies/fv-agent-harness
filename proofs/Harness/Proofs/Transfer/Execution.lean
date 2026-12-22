import Harness.Proofs.Transfer.Correct

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {origin : X86.State σ} {p : Pipe} {a : Word} {d b : Bytes} {rs : List Signal}

def TrapPc (ip : Word) := ip = pc 0x22 ∨ ip = pc 0x6d

def Caller (origin : X86.State σ) :=
  (∀ i ∈ internalSites, pc i ≠ stackTop origin) ∧ ¬ TrapPc (stackTop origin)

def copied (s : X86.State σ) (v : Word) : Nat :=
  if 0 < v.toInt ∧ v.toInt.toNat ≤ (gpr s 2).toNat then v.toInt.toNat else 0

structure Stop (σ : Type) where
  state : X86.State σ
  sent : Bytes
  pending : Bytes
  unused : List Signal
  returned : Bool

abbrev Answer (σ : Type) := Nat → Nat → X86.State σ → X86.State σ → Word → Bytes → Prop

inductive ExecutionBy (origin : X86.State σ) (answer : Answer σ) :
    X86.State σ → Bytes → Bytes → List Signal → Stop σ → Prop where
  | cpu {s t : X86.State σ} {d b : Bytes} {rs : List Signal} {z : Stop σ}
      (user : ¬ TrapPc s.RIP) (before : s.RIP ≠ stackTop origin)
      (step : stepTo s t) (tail : ExecutionBy origin answer t d b rs z) :
      ExecutionBy origin answer s d b rs z
  | ret {s : X86.State σ} {d b : Bytes} {rs : List Signal} (pc : s.RIP = stackTop origin) :
      ExecutionBy origin answer s d b rs ⟨s,d,b,rs,true⟩
  | wait {s : X86.State σ} {d b : Bytes} (atCall : TrapPc s.RIP) :
      ExecutionBy origin answer s d b [] ⟨s,d,b,[],false⟩
  | park {s : X86.State σ} {d b : Bytes} {rs : List Signal} {z : Stop σ}
      (atCall : TrapPc s.RIP) (tail : ExecutionBy origin answer s d b rs z) :
      ExecutionBy origin answer s d b (.park :: rs) z
  | reply {s t : X86.State σ} {d b : Bytes} {rs : List Signal} {z : Stop σ} {v : Word}
      (atCall : TrapPc s.RIP) (kernel : answer d.length b.length s t v
        (b.take (copied s v)))
      (tail : ExecutionBy origin answer t (d ++ b.take (copied s v)) (b.drop (copied s v)) rs z) :
      ExecutionBy origin answer s d b (.reply v :: rs) z

variable [DataModel σ]

abbrev Execution (origin : X86.State σ) (p : Pipe) (a : Word) :=
  ExecutionBy origin (Reply origin p a)

variable {z : Stop σ} {v : Word}

omit [DataModel σ] in
theorem Trap.pc_is_call (h : Trap p s a b) : TrapPc s.RIP := by
  rw [h.here.ip]
  unfold TrapPc
  cases p <;> decide

omit [DataModel σ] in
theorem Trap.copied (h : Trap p s a b) (v : Word) : copied s v = delta v b := by
  have le := (count_bounds h.live).2.1
  rw [CoreTransfer.copied,h.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp only [delta,valid,decide_eq_true_eq]

omit [DataModel σ] in
theorem internalSafe (c : Caller origin) (h : Internal s t) :
    ¬ TrapPc s.RIP ∧ s.RIP ≠ stackTop origin := by
  obtain ⟨i,mem,pos,_⟩ := h.site
  rw [pos.ip]
  have no : ∀ i ∈ internalSites, ¬ (pc i = pc 0x22 ∨ pc i = pc 0x6d) := by decide
  exact ⟨no i mem,c.1 i mem⟩

omit [DataModel σ] [MemoryModel σ] in
theorem deterministic (h : stepTo s t) (g : stepTo s u) : t = u := by
  unfold stepTo at h g
  rw [h] at g
  injection g with e
  injection e

variable {answer : Answer σ}

omit [DataModel σ] in
theorem Path.consume {n : Nat} (h : Path s t n) (c : Caller origin)
    (e : ExecutionBy origin answer s d b rs z) : ExecutionBy origin answer t d b rs z := by
  induction h with
  | nil => exact e
  | cons localStep _ ih =>
    have ok := internalSafe c localStep
    cases e with
    | cpu _ _ step tail => exact ih (deterministic step localStep.step ▸ tail)
    | ret pc => exact (ok.2 pc).elim
    | wait atCall | park atCall _ | reply atCall _ _ => exact (ok.1 atCall).elim

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem atReturn (c : Caller origin) (pc : s.RIP = stackTop origin) :
    ¬ TrapPc s.RIP := pc.symm ▸ c.2

omit [DataModel σ] [MemoryModel σ] in
theorem ExecutionBy.exit (e : ExecutionBy origin answer s d b rs z)
    (c : Caller origin) (pc : s.RIP = stackTop origin) : z = ⟨s,d,b,rs,true⟩ := by
  cases e with
  | cpu _ before _ _ => exact (before pc).elim
  | ret _ => rfl
  | wait atCall | park atCall _ | reply atCall _ _ => exact (atReturn c pc atCall).elim

omit [DataModel σ] [MemoryModel σ] in
theorem ExecutionBy.idle (e : ExecutionBy origin answer s d b [] z)
    (c : Caller origin) (h : TrapPc s.RIP) : z = ⟨s,d,b,[],false⟩ := by
  cases e with
  | cpu user _ _ _ => exact (user h).elim
  | ret pc => exact (atReturn c pc h).elim
  | wait _ => rfl

omit [DataModel σ] [MemoryModel σ] in
theorem ExecutionBy.parked (e : ExecutionBy origin answer s d b (.park :: rs) z)
    (c : Caller origin) (h : TrapPc s.RIP) : ExecutionBy origin answer s d b rs z := by
  cases e with
  | cpu user _ _ _ => exact (user h).elim
  | ret pc => exact (atReturn c pc h).elim
  | park _ tail => exact tail

omit [DataModel σ] in
theorem ExecutionBy.resumed (e : ExecutionBy origin answer s d b (.reply v :: rs) z)
    (c : Caller origin) (call : Trap p s (bump a d.length) b) :
    ∃ t, answer d.length b.length s t v (b.take (delta v b)) ∧
      ExecutionBy origin answer t (d ++ b.take (delta v b)) (b.drop (delta v b)) rs z := by
  rw [← call.copied]
  cases e with
  | cpu user _ _ _ => exact (user call.pc_is_call).elim
  | ret pc => exact (atReturn c pc call.pc_is_call).elim
  | reply _ kernel tail => exact ⟨_,kernel,tail⟩

end JobChannel.CoreTransfer
