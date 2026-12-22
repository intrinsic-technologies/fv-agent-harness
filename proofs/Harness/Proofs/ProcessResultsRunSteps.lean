import Harness.Proofs.ProcessResultsRunGuardSpec
import Harness.Proofs.ResultErrorSpec

set_option autoImplicit false
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness (literal)

structure Steps (check : Prop) (s t : CPU) : Prop where
  route : Route s t
  guarded : check → ProcessTools.Path ProcessTools.OffGate s t

variable {check : Prop} {s t u b : CPU} {c : Region}

theorem Steps.nil (s : CPU) : Steps check s s := ⟨.nil _,fun _ => .nil _⟩

theorem Steps.join (h : Steps check s t) (k : Steps check t u) : Steps check s u :=
  ⟨h.route.join k.route,fun on => (h.guarded on).join (k.guarded on)⟩

theorem offAt {pc : Nat} (ip : s.RIP = pcAt pc) (hi : 0x1000018e1 < (pcAt pc).toNat) :
    ProcessTools.OffGate s := by
  rw [← ip] at hi
  constructor
  · intro eq
    rw [eq] at hi
    exact (by decide : ¬ 0x1000018e1 < ToolIO.toolArgsReturnPC.toNat) hi
  · intro eq
    rw [eq] at hi
    exact (by decide : ¬ 0x1000018e1 < ToolIO.dispatchPC.toNat) hi

theorem Steps.late (p : ToolsTrace.LocalPath c s t)
    (high : 0x1000018e1 < (pcAt c.base).toNat := by decide) : Steps check s t := by
  refine ⟨.ofLocal p,fun _ => ?_⟩
  induction p with
  | nil => exact .nil _
  | @cons s t u member step _ ih =>
    have lo := Nat.lt_of_lt_of_le high member.1
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [eq] at lo
      exact (by decide : ¬ 0x1000018e1 < ToolIO.toolArgsReturnPC.toNat) lo
    · intro eq
      rw [eq] at lo
      exact (by decide : ¬ 0x1000018e1 < ToolIO.dispatchPC.toNat) lo

theorem Steps.library (p : ToolsTrace.LocalPath c b t)
    (step : ToolsTrace.Step s b) (off : ProcessTools.OffGate s)
    (low : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018d9 := by decide) :
    Steps check s t := by
  refine ⟨.cons step (.ofLocal p),fun _ => .cons off step ?_⟩
  clear step off
  induction p with
  | nil => exact .nil _
  | @cons a x y member one _ ih =>
    have hi := Nat.lt_of_lt_of_le member.2 low
    refine .cons ⟨?_,?_⟩ one ih
    · intro eq
      rw [eq] at hi
      exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat < 0x1000018d9) hi
    · intro eq
      rw [eq] at hi
      exact (by decide : ¬ ToolIO.dispatchPC.toNat < 0x1000018d9) hi

def Signing (check : Prop) : Prop :=
  ∀ {s a : CPU} {xs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → ToolsTrace.Pushed s a 0x1330 (pcAt ret) →
    (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ literal (toString (gpr s 6).toInt)) ∧
      (check → ProcessTools.Path ProcessTools.OffGate a t)

def Diagnostics (check : Prop) : Prop :=
  ∀ {s a : CPU} {ret : Nat} {xs path : Bytes} {name : String} {v : Word},
    ToolsTrace.Pushed s a 0x2270 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat → Accum s xs →
    Message (gpr s 7) (literal name) → gpr s 6 = v →
    ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, ErrorReturn s t ret (xs ++ ResultIO.failure name path v.toInt) ∧
      (check → ProcessTools.Path ProcessTools.OffGate a t)

theorem signing (signed : SignedDecimal) : Signing False := by
  intro s a xs ret buf room dst call low
  obtain ⟨t,done⟩ := signed buf room dst call low
  exact ⟨t,done,False.elim⟩

theorem diagnostics (errors : ErrorCall) : Diagnostics False := by
  intro s a ret xs path name v call low room space buf tag val str len
  obtain ⟨t,done⟩ := errors call low room space buf tag val str len
  exact ⟨t,done,False.elim⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run
