import Kernel.Proofs.FlowCertTransportEarlyHighValidate

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader UserMap
open Kernel.Proofs.Direct.ProcRecovery Kernel.Proofs.Direct.ProcRecovery.Load
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

early_guard_full Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.lookup
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Load.copyCall
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Load.copyReturn

kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Rules.map_page
kept_high Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.fill

variable {i : Fin 16} {s src info done start addr d count : Addr}
  {x y z t u : View} {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {m q : Ram}

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.High.Load.copyModule (hw : valid w) (h : Caller i s src info x)
    (a : Fragment i s done d start count 0x20648d y z)
    (source : memLoad y.ram (s-56) 64 = src) (im : Source.Module w r src y.ram)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i) :
    High.Guard w D (journal i) (memcpyCost count) z
      (fun v => Progress i s (done+count) y v ∧ FileBytes v.ram d (r.bytes w)
        start.toNat count.toNat) := by
  have hs : (s-128).toNat = s.toNat-128 := h.below 128 (by decide)
  have base := h.low
  have high := dst.high.lo
  unfold memcpyCost
  refine (High.Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Load.copyCall h a source im fit)).bind fun t c => ?_
  have frame : Frame (offLookup s) y.ram t.ram := by
    rw [c.mem]
    exact a.frame.trans (h.scratchFrame _ _)
  have image := h.scratchImage frame im.image
  have call := c.caller image fit dst (h.scratchBack frame back)
  have lim := moduleLimit image fit
  refine (High.Guard.memcpy (D := D) (J := journal i) call
    (.low hw (by omega)) (dst.offKey hw) (HighCopy.module_stable lim)
    (HighCopy.high_stable dst.high) (fun k hk v _ => dst.log k hk v)
    (by omega) (.inr (by omega))).bind fun u post => ?_
  refine High.Guard.ofGuard ((Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Load.copyReturn c post).weaken ?_)
  rintro v ⟨head,mem⟩
  refine ⟨⟨head,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    exact moduleBytes image fit post.copied

end Kernel.Proofs.Direct.NetRun.Early
