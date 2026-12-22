import Kernel.Proofs.ProcRecoveryColdValidate
import Kernel.Proofs.HighCertBootMap
import Kernel.Proofs.ProcRecoveryLoadStackMap

namespace Kernel.Proofs.Direct.ProcRecovery.Cold.High
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Registry UserMap LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem Rules.map_page {w : InitialWorld} {s : Fin 16} {va sp ret : Addr} {x : View}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (hw : valid w) (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    PC.High.Guard w D J (mapCost x.ram s va) x (MapPost s va sp ret x) :=
  PC.High.Guard.map_page hw h log

namespace Load
open Kernel.Proofs.Direct.ProcRecovery.Load

section
variable {i : Fin 16} {s src info done len va size : Addr} {x y z t u : View} {m q : Ram}
  {j : Nat}

theorem lookup (h : Caller i s src info x) (a : CopyHead i s done y)
    (more : done.toNat < len.toNat) (readLen : memLoad y.ram (s-112#64) 64 = len)
    (readVa : memLoad y.ram (s-104#64) 64 = va) (space : Space i y.ram)
    (small : Small (done+va)) (map : Mapped y.ram i (done+va)) :
    Guard 54 y (Resolved i s done len va y) := by
  refine (Checked.ProcRecovery.Cold.Load.copyTest h a readLen).bind (m := 51) fun _ b => ?_
  refine (Checked.ProcRecovery.Cold.Load.callLookup h b more readVa space).bind (m := 46) fun _ c => ?_
  refine (Guard.va_mapped c.call small (c.mapped h small map)).weaken ?_
  rintro t ⟨p,pa⟩
  refine ⟨⟨⟨?_,(p.regs 5 (by decide) (by decide)).trans c.bp,
    (p.regs 12 (by decide) (by decide)).trans c.proc⟩,
    (p.regs 15 (by decide) (by decide)).trans c.progress⟩,p.pc,
    (p.regs 3 (by decide) (by decide)).trans c.cur,
    (p.regs 14 (by decide) (by decide)).trans c.left,pa,c.frame h p⟩
  rw [p.sp]
  bv_omega
end

section
variable {i : Fin 16} {s src info va done len filesz d count : Addr}
  {x y z t u : View} {w : InitialWorld} {D : Addr → Prop}

theorem fill (hw : valid w) (h : Caller i s src info x) (a : Clipped i s done len va filesz y z)
    (zero : filesz.toNat ≤ done.toNat)
    (dst : Destination i (physical i (done+va)) (copyCount va len filesz done).toNat)
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    PC.High.Guard w D (journal i) (fillCost n) z
      (fun r => Progress i s (done+n) y r ∧ Bytes r.ram (physical i (done+va)).toNat n.toNat
        (fun _ => 0)) := by
  have hs : (s-128).toNat = s.toNat-128 := h.below 128 (by decide)
  have base := h.low
  dsimp only [fillCost]
  refine (PC.High.Guard.ofGuard (Checked.ProcRecovery.Cold.Load.fillCall h a zero (a.fillBytes zero) dst back)).bind
    fun t c => ?_
  refine (PC.High.Guard.memset c.call (dst.offKey hw) (D := D) (J := journal i)
    (fun k hk => dst.log k hk _) (by omega)).bind fun u post => ?_
  refine PC.High.Guard.ofGuard ((Checked.ProcRecovery.Cold.Load.fillReturn c post).weaken ?_)
  rintro r ⟨head,mem⟩
  refine ⟨⟨head,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    have zeroByte : Fill.value t = 0 := by rw [Fill.value,c.zero]; rfl
    simpa only [zeroByte] using post.filled
end

section
variable {i : Fin 16} {s src info done start addr d count : Addr}
  {x y z t u : View} {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {m q : Ram}

theorem copyModule (hw : valid w) (h : Caller i s src info x)
    (a : Fragment i s done d start count 0x20648d y z)
    (source : memLoad y.ram (s-56) 64 = src) (im : Source.Module w r src y.ram)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i) :
    PC.High.Guard w D (journal i) (memcpyCost count) z
      (fun v => Progress i s (done+count) y v ∧ FileBytes v.ram d (r.bytes w)
        start.toNat count.toNat) := by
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
  refine ⟨⟨head,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    exact moduleBytes image fit post.copied
end

end Load

end Kernel.Proofs.Direct.ProcRecovery.Cold.High
