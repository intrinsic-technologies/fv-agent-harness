import Kernel.Proofs.VisitChmodResolve

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ChmodCall ResolveInputs
  ChmodResolved ChmodDone chmodUpdate chmodPosition Scratch)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y z : View}
    {Q : View → Prop} {Rz : Check} {m : Ram} {cv : View}

theorem filterOutside {p : Addr} (hp : Window 0x62a9c0 22 p) : Inputs p ∧ ¬ Scratch p := by
  unfold Window at hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold Scratch Window
  omega

theorem chmodFilter (m : Ram) (hn : n < 256) (arg : Addr) :
    Frame (Window 0x62a9c0 22) m (chmodUpdate m n arg) := by
  have pos : 0x222ae0 ≤ (KernelObjects.Ramfs.inodeAddr n + 16).toNat ∧
      (KernelObjects.Ramfs.inodeAddr n + 16).toNat + 4 ≤ 0x4292e0 := chmodPosition hn
  unfold chmodUpdate
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem ChmodDone.filter (pre : ChmodResolved x.regs x.ram y)
    (done : ChmodDone x.regs y.ram i z) (mt : Matches z cv) :
    Frame (Window 0x62a9c0 22) x.ram cv.ram := by
  obtain ⟨r,_,t,out,write⟩ := done
  have post : Frame Inputs t cv.ram := out.ram ▸ mt.mem
  have first : Frame (Window 0x62a9c0 22) x.ram y.ram :=
    pre.frame.mono fun _ hp => filterOutside hp
  have mid : Frame (Window 0x62a9c0 22) y.ram t := by
    rcases write with rfl | ⟨n,hn,_,rfl⟩
    · exact .refl _
    · exact chmodFilter _ hn _
  exact first.trans (mid.trans (post.mono fun _ hp => (filterOutside hp).1))

variable [Kernel.Proofs.NetworkConfig]

theorem chmodBodyF
    (resolver : ∀ {t c}, ChmodCall (view h).regs (view h).ram (view c) →
      ResolveInputs w e i c → SlotModel.KernelState c → restricted w c.cpu.external →
      ∃ p, Resume.PlanCost e sig Rz p t c (Resolve.CallResult w e sig t c 0x123fe30 0x204342))
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 10 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyStep w e sig Rz) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = 0x204310 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := followLeafV (k := l) b handler rd kc (AvoidCert.atPc pc
    (FamilyFiles.Framed.chmodCall (view h).regs (view h).flags (view h).ram i
      entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig (BodyStep w e sig Rz) (14+m) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable
    (front.map (Q := BodyStep w e sig Rz) fun _ _ _ _ _ hit => .inl hit)
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,resolve⟩ := resolver (t := t) out inputs first.kernel hc
  suffices ∃ m, Resume.PlanCost e sig (BodyStep w e sig Rz) (p+m) t c (fun t' d =>
      EndAt w e sig b l h t' d ∧ (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame (Window 0x62a9c0 22) h.cpu.external d.cpu.external) by
    obtain ⟨m,path⟩ := this
    exact ⟨p+m,path⟩
  apply RunGuardCold.Cost.bindVariable
    (resolve.map (Q := BodyStep w e sig Rz) fun _ _ _ _ _ hit => .inr hit)
  intro u d result
  have second := FamilyFiles.resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  obtain ⟨n,proof⟩ := FamilyFiles.Framed.ChmodResolved.finish ready entry.proc
  refine ⟨n,((followLeafV (k := u) b handler result.ready result.kernel proof).map
    (Q := BodyStep w e sig Rz) fun _ _ _ _ _ hit => .inl hit).weaken ?_⟩
  rintro t' f ⟨_,last,z',done,matchF⟩
  have facts := FamilyFiles.ChmodDone.atReturn (w := w) (x := view h) ready entry.uid done matchF
    last.ready.present
  exact ⟨facts.endAt ((first.trans second).trans last),facts.value,ChmodDone.filter ready done matchF⟩

theorem chmodRowBodyF
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y)
    (hd : SysTransition.Handler y (10 : Addr).toNat 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RowStep w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) := by
  obtain ⟨cost,pos,plan⟩ := chmodBodyF (b := b) (Rz := Paths.BodyTick w e sig b)
    (fun {t c} out inputs kc' hc => by
      obtain ⟨p,_,run⟩ := ChmodCall.resolveS (t := t) (kernelHandler call.env) entry out
        inputs kc' hc
      exact ⟨p,Paths.pathTypedS b rd.world hc run⟩)
    src call pre ent hist fresh hd mt entry rd kc hm
  exact ⟨cost,pos,plan.map fun _ _ _ _ _ hit => ⟨rd.world,hit⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
