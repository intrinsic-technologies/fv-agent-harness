import Kernel.Proofs.ChildCreatePeerFstat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.FsRun (TableBytes)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a : PlatformState} {k j l : Nat} {rs : Direct.ProcessRun.Regs}
    {m : Ram} {n : BitVec 16} {x : View}

abbrev ChildDentsEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
    Frame TableBytes h.cpu.external c.cpu.external

theorem DentsCopied.childEndAt (a0 : DentsCopied (view h).regs (view h).ram n j (view a))
    (handler : KernelHandler w e sig) (seg : SegEnd w e sig b l h k a)
    (bound : j ≤ 56) (valid : Fcntl.Valid n) :
    ∃ cost, Resume.PlanCost e sig (DentsLeaf w e sig) cost k a (ChildDentsEnd w e sig b l h) := by
  obtain ⟨cost,r,data,nb,_,cert⟩ := a0.finishF bound valid
  have path := Registry.PC.Avoid.followOther (i := k) (Widen.input fun _ hp => DentsProtected.input hp)
    handler seg.ready seg.kernel cert (.refl _)
  refine ⟨cost,path.history.weaken ?_⟩
  rintro u f ⟨span,_,rd,kc,kp,dk,mx,x,out,mt⟩
  obtain ⟨last,kept⟩ := dentsSegment (b := b) seg.ready rd kc kp dk mx span
  have all := seg.trans last
  have fr : Frame DentsProtected h.cpu.external f.cpu.external :=
    (a0.base.frame.mono fun _ hp => hp.before).trans kept
  have fields : Frame TableBytes h.cpu.external f.cpu.external := fr.mono fun _ hp => .inr hp
  refine ⟨⟨all.body,all.ready,all.kernel,all.kept,all.data,all.backing,all.tables,all.memory,
    all.prior,all.mx,mt.pc.trans out.pc,by rw [mt.regs,out.sp],by rw [mt.regs,out.bx],
    by rw [mt.regs,out.stride],fr.mono fun _ hp => .inl (.inl hp),?_,TableBytes.channels fields⟩,?_,fields⟩
  · intro rt
    exact rt.fields fields fun p _ _ hp => all.backing p hp
  · rw [mt.regs,out.value]
    exact nb

theorem childDentsEarly {cost : Nat} {r : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e h) (kc : KernelState h)
    (nb : r ≠ KernelObjects.Dispatch.kBlock)
    (proof : Framed.Proof cost (view h) (Spilled (view h).regs (view h).ram r)) :
    Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost l h (ChildDentsEnd w e sig b l h) := by
  refine (VisitChmod.followLeafV (k := l) b handler rd kc proof).weaken ?_
  rintro t c ⟨_,seg,z,out,mt⟩
  have back : StatReturn (view h).regs z.ram r z :=
    ⟨out.pc,out.sp,out.bx,out.stride,out.value,rfl⟩
  obtain ⟨last,value⟩ := back.endAt mt seg (out.frame.mono fun _ hp => hp.2) nb
  exact ⟨last,value,(out.frame.mono (Q := TableBytes) fun _ hp => FstatVisit.childTableOutside hp).trans
    (mt.mem.mono fun _ hp => hp.records.input)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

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

theorem DentsInput.childSend (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c) (bound : j ≤ 56)
    (buf : DentsCopy (view h).regs (view h).ram (fstatNumber h i) j (view c)) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k c (ChildDentsEnd w e sig b l h) := by
  have ctx := fd.ctx.afterDents seg buf.base.frame
  obtain ⟨n,track⟩ := buf.trackS bound fd.entry.proc ctx
  have copy := vOutPlanS (B := DentsVisitStep w e sig) (base := b) (k := k) handler
    ctx.ready seg.kernel
    (filesRestricted seg ctx.ready.world hm) fd.entry.slot
    (fun hit => .inr (.inr ⟨i,hit⟩)) track
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (n+1+len) k c
      (ChildDentsEnd w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨n+1+len,path⟩
  apply RunGuardCold.Cost.bindVariable copy
  rintro t d ⟨middle,y,res,mt⟩
  obtain ⟨len,path⟩ := (buf.copied res mt).childEndAt handler (seg.trans middle) bound fd.valid
  exact ⟨len,path.map fun _ _ _ _ _ hit => ⟨.inr (.inl hit),dentsPaired ctx.ready.world hit⟩⟩

theorem DentsPacked.finishChild (packed : DentsPacked w e sig b (fstatNumber h i) l h k c)
    (fd : DentsInput w e i h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k c (ChildDentsEnd w e sig b l h) := by
  obtain ⟨seg,base,pc,count,bound,cur⟩ := packed
  have first := vFollowLeaf (B := DentsVisitStep w e sig) (base := b) (k := k) handler
    seg.ready seg.kernel (fun hit => .inl hit) (cur.copy base pc)
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (7+len) k c
      (ChildDentsEnd w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨7+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t a ⟨_,front,x,buf,mt⟩
  exact fd.childSend handler hm (seg.trans front) bound (buf.transfer mt)

theorem childDents {n : Nat} {ip : Addr} {a : PlatformState} {x y : View}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 11 0x200cae x)
    (mt : Matches x (view h)) (ae : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (DentsVisit w e sig b) cost l h
      (ChildDentsEnd w e sig b l h) := by
  have pc : (view h).pc = 0x2043b0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  rcases dentsSplit pc ae with ⟨cost,r,pos,nb,proof⟩ | ⟨small,slot,dir,space⟩
  · have path := childDentsEarly (b := b) (l := l) handler rd kc nb proof
    exact ⟨cost,pos,path.map fun _ _ _ _ _ hit => dentsOrdinary rd.world hit⟩
  have ctx := resolveInputs src call pre ent hist fresh hd mt ae (.zero _ _) (.refl _) rd
  have fd : DentsInput w e i h := ⟨ctx.context,ae,small,slot,dir,space⟩
  obtain ⟨cost,pos,path⟩ := fd.directoryV (b := b) (l := l) handler pc kc hm
  obtain ⟨len,run⟩ := RunGuardCold.Cost.bindVariable path (S := ChildDentsEnd w e sig b l h)
    fun packed => packed.finishChild fd handler hm
  exact ⟨cost+len,by omega,run⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
