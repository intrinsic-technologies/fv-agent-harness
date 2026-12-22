import Kernel.Proofs.VisitRandomCallRow
import Kernel.Proofs.RunGuardFreshKeepPoll
import Kernel.Proofs.SysTransitionSlotReplayPath
import Kernel.Proofs.VisitRandomCallRoute

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CodeCheck)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

theorem filter_input {p : Addr} (hp : Window 0x62a9c0 22 p) : Inputs p := by
  unfold Window at hp
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem filter_outside (i : Fin 16) {p : Addr} (hp : Window 0x62a9c0 22 p) :
    SysTransition.OutsideCall i p := by
  have := i.isLt
  unfold Window at hp
  unfold SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
  rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
  omega

theorem filter_protected {m : Nat} (hm : m ≤ 4096) {p : Addr} (hp : Window 0x62a9c0 22 p) :
    Direct.RandomRun.protectedByReturn i m p := by
  unfold Window at hp
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold Window; omega
  · unfold Rng.OutsideState Window; omega
  · unfold Direct.RandomRun.outsideBuffer Window; omega
  · intro hit
    have := UserState.slot_high (s := i) hit
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem randomTypedLocal (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 33) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1))
      (fun l d => ∃ r cost, 0 < cost ∧ Pick w e sig b j n i ip r cost l d ∧
        UserResources w d ∧ Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) := by
  have hw : valid w := entry.here.boot.1
  have he := call.env
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,plan1⟩ := entryPlan call nr
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted entry.here.boot).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (plan1.history.map (Q := CallTick i w e sig b)
      fun _ _ _ _ _ s => .inl s)
    (S := fun l d => ∃ r cost, 0 < cost ∧ Pick w e sig b j n i ip r cost l d ∧
        UserResources w d ∧ Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) (by
    rintro l c ⟨_,_,k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
    have hd33 : SysTransition.Handler y 33 0x200cae x := by
      rw [nr] at hd
      exact hd
    have inp := entryInputs call entry.src pre hist sel fresh hd33 mt
    have hm : restricted w c.cpu.external :=
      UserAlloc.Vm.restrictedSpan (model := b)
        ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
          (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) mem0
    obtain ⟨nb,planb⟩ := bodyPaired (sig := sig) (l := l) hw he b inp sel.root hm
    have carried := SysTransition.costCarry
      (X := fun _ z _ _ => UserRun.TrapBacked z.cpu.external)
      (H := fun _ z => UserRun.TrapBacked z.cpu.external) planb.history sel.memory.trap
      (fun _ hit cur => ⟨cur,SysTransition.TrapSecure.trapBacked
        (SysTransition.CodeCheck.control hit.1.1).1 cur⟩)
    obtain ⟨m2,plan2⟩ := RunGuardCold.Cost.bindVariable
      (carried.history.map (Q := CallTick i w e sig b) fun _ _ _ _ _ h => .inr h)
      (S := fun l d => ∃ r cost, 0 < cost ∧ Pick w e sig b j n i ip r cost l d ∧
        UserResources w d ∧ Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) (by
      rintro l2 c2 ⟨_,le,⟨⟨spanP,_,⟨⟨spanR,_,⟨⟨res,kc2⟩,_⟩⟩,_⟩⟩,_⟩⟩
      have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => .inr (.inr h.2)
      have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
          (RandomRun.UserWrite i) w e sig) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => (SysTransition.CodeCheck.control h.1.1).1
      have mxB : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR c2.cpu.MXCSR :=
        RunGuardCold.mxcsrSpan spanR fun h => (SysTransition.CodeCheck.check (h.1.widen h.2)).1.2
      have rp := randomFinish entry.src call pre ent hist sel.ready sel.kernel kp dk fresh hd33 mt
        body secure mxB res kc2
      have value : (view c2).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
        obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
        have hv : (view c2).regs[0] = z.regs[0] := by rw [rel.regs]
        intro eq
        apply out.active
        rw [← hv,eq]
      have long : j+1+(c0+183) ≤ l2 := by omega
      have fJA : Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external a.cpu.external :=
        ent.frame.mono fun _ hp => filter_input hp
      have fAC : Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external :=
        (RunGuardCold.Fresh.toEntry fresh hd33 mt).mono fun _ hp => ⟨filter_input hp,filter_outside i hp⟩
      have fCC : Frame (Window 0x62a9c0 22) c.cpu.external c2.cpu.external := by
        obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
        exact (out.frame.mono fun _ hp => filter_protected (Direct.RandomRun.capped_bound _) hp).trans
          (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (filter_input hp))
      refine ⟨14,((Replied.answerFramed he entry.here entry.src chk call rp long value).history.map
        (Q := CallTick i w e sig b) fun _ _ _ _ _ s => .inl (.inr s)).weaken ?_⟩
      rintro l3 d ⟨reply,_,pk,ures,keep⟩
      have fCD : Frame (Window 0x62a9c0 22) c2.cpu.external d.cpu.external :=
        reply.fold (fun _ z => Frame (Window 0x62a9c0 22) c2.cpu.external z.cpu.external) (.refl _)
          fun _ _ _ _ prev _ s => prev.trans s.configFrame
      exact ⟨_,_,by omega,pk,ures,keep,((fJA.trans fAC).trans fCC).trans fCD⟩)
    exact ⟨nb+m2,plan2⟩)
  exact ⟨c0+183+m,by omega,plan⟩

theorem liftCall {number : Addr} {V : Resume.Post} {m : Nat} (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = number)
    (path : Resume.PlanCost e sig (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1)) V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m (j+1) (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  have db : DebugProtection w e sig b := fun actual atDb ent pre =>
    NetRun.debugDeliveryProtected hb actual atDb ent pre
  exact passivePlan hb entry.here.covered dev reg entry.balance entry.calibrated
    entry.current.1 path (fun {k a c obs} hit => by
      rcases hit with pre | ⟨⟨_,sp⟩,_⟩
      · have p := Prefix.passive (b := b) hb.1 pre
        exact ⟨p.2.1,p.1⟩
      · exact ⟨sp.strong,sp.1.2.2.2.2.1⟩) (fun {k} cov span edge hit => by
      rcases hit with pre | ⟨⟨rt,sp⟩,back⟩
      · exact prefixVisitEffects hb db edge pre
      · have chk := rt.1.widen rt.2
        have step := (SysTransition.CodeCheck.control chk).1
        have fr := SysTransition.PipeEffects.frame hb.1 step
          (fun p v mem hp => (SysTransition.CodeCheck.check chk).1.1 p v mem (.inr hp))
        have access : PassiveAccess e sig b k := by
          by_cases zero : i = 0
          · subst zero
            have o := call.start.origin
            have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
            have r0 := call.start.request svc
            rw [nr] at r0
            exact .request (callRequest hb r0 entry.here.covered span)
          · exact SysTransition.edgeAccess step.priv.1
              (SysTransition.SlotEdge.protected hb rfl edge
                (SysTransition.CodeCheck.slotEdge rt.1) zero back)
        exact SysTransition.PipeEffects.effects hb.1 chk (userWrite_nic hb.1)
          (SysTransition.receiveCopy_of_safe (SysTransition.CodeCheck.check rt.1).2) access
          (VisitInvariant.ordinary hb edge sp.1.2.2.2.2.1 sp.1.2.1 step.priv.2
            (fr.mono fun _ hp => .inl (.inr hp)) (fr.mono fun _ hp => .inr (.inl hp))
            (fr.mono fun _ hp => .inr (.inr (.inl hp)))))

end Kernel.Proofs.Direct.SlotModel.RandomRow
