import Harness.Proofs.ProcessResultsListGuard
import Harness.Proofs.ProcessResultsOverflowGuardSpec
import Harness.Proofs.ResultErrorGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {check : Prop} {s t a : CPU}

def PathIf (check : Prop) (s t : CPU) : Prop := check → Safe s t

theorem PathIf.join (h : PathIf check s a) (g : PathIf check a t) : PathIf check s t :=
  fun test => (h test).join (g test)

theorem PathIf.after (h : PathIf check s a) (g : Safe a t) : PathIf check s t :=
  fun test => (h test).join g

def StringCall (check : Prop) : Prop :=
  ∀ {s a : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ToolsTrace.Pushed s a 0x1190 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ bs) ∧ PathIf check a t

def CharCall (check : Prop) : Prop :=
  ∀ {s a : CPU} {xs : Bytes} {b : UInt8} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → octet s 6 = b.toBitVec →
    ToolsTrace.Pushed s a 0x1210 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ [b]) ∧ PathIf check a t

def ReportCall (check : Prop) : Prop :=
  ∀ {s a : CPU} {ret : Nat} {xs path : Bytes} {name : String} {v : Word},
    ToolsTrace.Pushed s a 0x2270 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat → Accum s xs →
    Message (gpr s 7) (literal name) → gpr s 6 = v →
    ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, ErrorReturn s t ret (xs ++ ResultIO.failure name path v.toInt) ∧ PathIf check a t

theorem StringCall.ordinary (append : Overflow.AppendString) : StringCall False := by
  intro s a src xs bs ret buf room range sep data dst fromPtr call small
  obtain ⟨t,out⟩ := append buf room range sep data dst fromPtr call small
  exact ⟨t,out,fun h => h.elim⟩

theorem StringCall.guarded (append : Overflow.GuardedAppendString) : StringCall True := by
  intro s a src xs bs ret buf room range sep data dst fromPtr call small
  obtain ⟨t,out,path⟩ := append buf room range sep data dst fromPtr call small
  exact ⟨t,out,fun _ => path⟩

theorem CharCall.ordinary (put : Overflow.AppendChar) : CharCall False := by
  intro s a xs b ret buf room dst arg call small
  obtain ⟨t,out⟩ := put (b := b) buf room dst arg call small
  exact ⟨t,out,fun h => h.elim⟩

theorem CharCall.guarded (put : Overflow.GuardedAppendChar) : CharCall True := by
  intro s a xs b ret buf room dst arg call small
  obtain ⟨t,out,path⟩ := put (b := b) buf room dst arg call small
  exact ⟨t,out,fun _ => path⟩

theorem ReportCall.ordinary (err : ErrorCall) : ReportCall False := by
  intro s a ret xs path name v call small room low buf msg reg data short
  obtain ⟨t,out⟩ := err (name := name) call small room low buf msg reg data short
  exact ⟨t,out,fun h => h.elim⟩

theorem ReportCall.guarded (err : GuardedErrorCall) : ReportCall True := by
  intro s a ret xs path name v call small room low buf msg reg data short
  obtain ⟨t,out,safe⟩ := err (name := name) call small room low buf msg reg data short
  exact ⟨t,out,fun _ => safe⟩

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
