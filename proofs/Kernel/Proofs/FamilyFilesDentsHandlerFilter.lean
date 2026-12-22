import Kernel.Proofs.FamilyFilesDentsFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open VisitStatPath (vFollowLeaf vOutPlanS)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h c : PlatformState} {i : Fin 16} {l k j : Nat}

theorem DentsInput.sendDentsF (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c) (bound : j ≤ 56)
    (buf : DentsCopy (view h).regs (view h).ram (fstatNumber h i) j (view c)) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k c (DentsEndF w e sig b l h) := by
  have ctx := fd.ctx.afterDents seg buf.base.frame
  obtain ⟨n,track⟩ := buf.trackS bound fd.entry.proc ctx
  have copy := vOutPlanS (B := DentsVisitStep w e sig) (base := b) (k := k) handler
    ctx.ready seg.kernel
    (filesRestricted seg ctx.ready.world hm) fd.entry.slot
    (fun hit => .inr (.inr ⟨i,hit⟩)) track
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (n+1+len) k c
      (DentsEndF w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨n+1+len,path⟩
  apply RunGuardCold.Cost.bindVariable copy
  rintro t d ⟨middle,y,res,mt⟩
  obtain ⟨len,path⟩ := (buf.copied res mt).endAtF handler (seg.trans middle) bound fd.valid
  exact ⟨len,path.map fun _ _ _ _ _ hit => ⟨.inr (.inl hit),dentsPaired ctx.ready.world hit⟩⟩

theorem DentsPacked.finishF (packed : DentsPacked w e sig b (fstatNumber h i) l h k c)
    (fd : DentsInput w e i h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k c (DentsEndF w e sig b l h) := by
  obtain ⟨seg,base,pc,count,bound,cur⟩ := packed
  have first := vFollowLeaf (B := DentsVisitStep w e sig) (base := b) (k := k) handler
    seg.ready seg.kernel (fun hit => .inl hit) (cur.copy base pc)
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (7+len) k c
      (DentsEndF w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨7+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t a ⟨_,front,x,buf,mt⟩
  exact fd.sendDentsF handler hm (seg.trans front) bound (buf.transfer mt)

theorem dentsBodyF {n : Nat} {ip : Addr} {a : PlatformState} {x y : View}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 11 0x200cae x)
    (mt : Matches x (view h)) (ae : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (DentsVisit w e sig b) cost l h
      (DentsEndF w e sig b l h) := by
  have pc : (view h).pc = 0x2043b0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  rcases dentsSplit pc ae with ⟨cost,r,pos,nb,proof⟩ | ⟨small,slot,dir,space⟩
  · have path := dentsEarlyF (b := b) (l := l) handler rd kc nb proof
    exact ⟨cost,pos,path.map fun _ _ _ _ _ hit => dentsOrdinary rd.world hit⟩
  have ctx := resolveInputs src call pre ent hist fresh hd mt ae (.zero _ _) (.refl _) rd
  have fd : DentsInput w e i h := ⟨ctx.context,ae,small,slot,dir,space⟩
  obtain ⟨cost,pos,path⟩ := fd.directoryV (b := b) (l := l) handler pc kc hm
  obtain ⟨len,run⟩ := RunGuardCold.Cost.bindVariable path (S := DentsEndF w e sig b l h)
    fun packed => packed.finishF fd handler hm
  exact ⟨cost+len,by omega,run⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
