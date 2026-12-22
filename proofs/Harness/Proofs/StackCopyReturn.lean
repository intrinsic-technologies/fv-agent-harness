import Harness.Proofs.CopyLocals
import Harness.Proofs.CopyReload

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Transfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop Startup Startup.Window
open JobChannel.HTTPS.Agent.Low.Direct (Flow atLoop)
variable {r : KernelRun} {k l n i : Nat} {sp root buf hub : Word}
variable {d : Bool} {who : Fin 16} {live : Present} {P : Word → Prop}

theorem IndexAt.keep (h : IndexAt (r.state k).cpu.external sp who)
    (fl : Flow r k l P) (off : ∀ x, sp.toNat+12 ≤ x.toNat → x.toNat < sp.toNat+16 → ¬ P x) :
    IndexAt (r.state l).cpu.external sp who := by
  have start := h.start
  have endAt := h.endAt
  have each (i : Nat) (lt : i < 4) :
      (r.state l).cpu.external[sp+12+BitVec.ofNat 64 i]? =
      (r.state k).cpu.external[sp+12+BitVec.ofNat 64 i]? := by
    have addr := Pipes.small_add (a := sp+12) (i := i) (by omega)
    exact fl.frame _ (.inl (by omega)) (off _ (by omega) (by omega))
  refine ⟨fl.cell h.toCell,⟨h.read.lo,h.read.hi,?_⟩,endAt,start,?_⟩
  · intro j hj
    rw [each j hj]
    exact h.read.live j hj
  · exact (memLoad_congr fun j hj => congrArg (fun o : Option UInt8 => o.getD 0) (each j hj)).trans h.value

theorem Cursor.resume (cur : Cursor r k root who d buf hub n) (o : Ordinary r)
    (here : Reached r l root (atLoop d 0x205a4c))
    (ptr : reg (stage r l) 4 = reg (stage r k) 4)
    (kept : ∀ j, j = 3 ∨ j = 5 ∨ j = 14 ∨ j = 15 →
      reg (stage r l) j = reg (stage r k) j)
    (pa : reg (stage r l) 12 = userAt (homeOf who) buf)
    (count : reg (stage r l) 13 = num i) (le : i ≤ n)
    (mapped : IsMapped live buf.toNat)
    (fl : Flow r k l P)
    (idx : IndexAt (r.state l).cpu.external (reg (stage r k) 4) who) :
    Still r l (l+4+2) ∧ reg (stage r (l+4+2)) 4 = reg (stage r k) 4 ∧
      Cursor r (l+4+2) root who d (buf + num i) (hub + num i) (n-i) := by
  obtain ⟨op,bx,left,bounce⟩ := reload o here
    ((kept (userReg d) (by cases d <;> decide)).trans cur.bx)
    ((kept 3 (by decide)).trans cur.left)
    ((kept (bounceReg d) (by cases d <;> decide)).trans cur.buffer) count le
  have nz : reg (stage r (l+4)) 12 ≠ 0 := by
    rw [op.kept 12 (by decide),pa]
    have lower := (placeUser who mapped).1
    intro eq
    rw [eq] at lower
    exact (by decide : ¬2^32 ≤ (0#64).toNat) lower
  have back := nonnull o op.dest nz
  have tail := op.still.trans back.still
  have sp' : reg (stage r (l+4+2)) 4 = reg (stage r k) 4 :=
    (back.kept 4 (by simp)).trans ((op.kept 4 (by decide)).trans ptr)
  refine ⟨tail,sp',⟨back.dest,?_,?_,?_,(back.kept _ (by simp)).trans bx,
    (back.kept 3 (by simp)).trans left,(back.kept _ (by simp)).trans bounce⟩⟩
  · rw [back.kept 5 (by simp),op.kept 5 (by decide),kept 5 (by decide),cur.bp,sp']
  · rw [sp']
    exact idx.above (.plain tail.frame)
  · rw [sp']
    exact cur.room.move fun _ c => (fl.cell c).transport tail.frame

end JobChannel.HTTPS.Agent.Low.Transfer
