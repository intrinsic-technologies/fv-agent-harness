import Kernel.Proofs.ProcessLaunchCopyLoop
import Kernel.Proofs.ProcRecoveryColdLoad

namespace Kernel.Proofs.Direct.ProcRecovery
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

elf_guard Load.copyDoneExact
boundary_direction ProcRecovery.Cold.Load.copyDoneExact

end Kernel.Proofs.Direct.ProcRecovery

namespace Kernel.Proofs.Direct.ProcRecovery.Cold.High
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Registry UserMap LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace Load
open Kernel.Proofs.Direct.ProcRecovery.Load

section
variable {i : Fin 16} {s src info done len va filesz : Addr}
  {x y z : View} {w : InitialWorld} {D : Addr → Prop}

theorem fillExact (hw : valid w) (h : Caller i s src info x) (a : Clipped i s done len va filesz y z)
    (zero : filesz.toNat ≤ done.toNat)
    (dst : Destination i (physical i (done+va)) (copyCount va len filesz done).toNat)
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    PC.High.Guard w D (journal i) (fillCost n) z
      (fun r => (Progress i s (done+n) y r ∧ Bytes r.ram (physical i (done+va)).toNat n.toNat
        (fun _ => 0)) ∧ Frame (Others i (physical i (done+va)) n.toNat) y.ram r.ram) := by
  have hs : (s-128).toNat = s.toNat-128 := h.below 128 (by decide)
  have base := h.low
  dsimp only [fillCost]
  refine (PC.High.Guard.ofGuard (Checked.ProcRecovery.Cold.Load.fillCall h a zero (a.fillBytes zero) dst back)).bind
    fun t c => ?_
  refine (PC.High.Guard.memset c.call (dst.offKey hw) (D := D) (J := journal i)
    (fun k hk => dst.log k hk _) (by omega)).bind fun u post => ?_
  refine PC.High.Guard.ofGuard ((Checked.ProcRecovery.Cold.Load.fillReturn c post).weaken ?_)
  rintro r ⟨head,mem⟩
  refine ⟨⟨⟨head,?_⟩,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    have zeroByte : Fill.value t = 0 := by rw [Fill.value,c.zero]; rfl
    simpa only [zeroByte] using post.filled
  · rw [mem]
    exact othersFrame h a.frame c.mem post.frame
end

section
variable {i : Fin 16} {s src info done d start count : Addr}
  {x y z : View} {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role}

theorem copyModuleExact (hw : valid w) (h : Caller i s src info x)
    (a : Fragment i s done d start count 0x20648d y z)
    (source : memLoad y.ram (s-56) 64 = src) (im : Source.Module w r src y.ram)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i) :
    PC.High.Guard w D (journal i) (memcpyCost count) z
      (fun v => (Progress i s (done+count) y v ∧ FileBytes v.ram d (r.bytes w)
        start.toNat count.toNat) ∧ Frame (Others i d count.toNat) y.ram v.ram) := by
  have hs : (s-128).toNat = s.toNat-128 := h.below 128 (by decide)
  have base := h.low
  have high := dst.high.lo
  unfold memcpyCost
  refine (PC.High.Guard.ofGuard (Checked.ProcRecovery.Cold.Load.copyCall h a source im fit)).bind fun t c => ?_
  have frame : Frame (offLookup s) y.ram t.ram := by
    rw [c.mem]
    exact a.frame.trans (h.scratchFrame _ _)
  have image := h.scratchImage frame im.image
  have call := c.caller image fit dst (h.scratchBack frame back)
  have lim := moduleLimit image fit
  refine (PC.High.Guard.memcpy (D := D) (J := journal i) call
    (.low hw (by omega)) (dst.offKey hw) (HighCopy.module_stable lim)
    (HighCopy.high_stable dst.high) (fun k hk v _ => dst.log k hk v)
    (by omega) (.inr (by omega))).bind fun u post => ?_
  refine PC.High.Guard.ofGuard ((Checked.ProcRecovery.Cold.Load.copyReturn c post).weaken ?_)
  rintro v ⟨head,mem⟩
  refine ⟨⟨⟨head,?_⟩,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    exact moduleBytes image fit post.copied
  · rw [mem]
    exact othersFrame h a.frame c.mem post.frame
end

end Load
end Kernel.Proofs.Direct.ProcRecovery.Cold.High

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

elf_path ProcRecovery.Load.copySegmentExact

end Kernel.Proofs.Direct.ProcRecovery.Cold
