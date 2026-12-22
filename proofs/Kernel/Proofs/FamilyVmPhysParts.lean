import Kernel.Proofs.FamilyVmPhysMemoryHead
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall raxCell rax_field AtSchedule)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open SlotModel.UserAlloc.Brk (allowed value)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem originalWords {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {j k : Nat} {i : Fin 16} {ip r : Addr} {m : Ram}
    (ent : AtDispatchEntry w e sig b j i ip k a) (words : AnswerWords i (view a) r m) :
    AnswerWords i (view (traceWith e sig b (j+1))) r m := by
  intro q hq
  have word := words q hq
  rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
  exact word

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip : Addr}

theorem pgrowReadyX {T : Check} {u z : View}
    (toEdge : ∀ {t : Nat} {x y : PlatformState} {o : StepObs},
      Edge e sig t x y o → T t x y o → MapEdge w e sig t x y o)
    (toChk : ∀ {t : Nat} {x y : PlatformState} {o : StepObs},
      T t x y o → CheckedTick w e sig b t x y o)
    (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (lo1 : j+1 ≤ k) (ent : AtDispatchEntry w e sig b j i ip k a)
    (vm : Span e sig T k a l c) (lo2 : k + 24 ≤ l)
    (sel : Selected w e i c) (dc : DataKept a c) (dmac : FlowCert.DmaBacked c.cpu.external)
    (r : Started i 18 (view a) u)
    (wordsU : ∀ q, q < 22 → WordAt u.ram (cell (procTF i) q) (SysTransition.trapWord (view a).regs q))
    (ok : allowed i u) (pz : GrowPosted i u u.regs[6] z) (mz : Matches z (view c))
    (bb : BrkBounds a.cpu.external i) :
    (∃ r, RunGuardCold.AnswerReady w e sig b (UserResources w) i r l c) ∧
      Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external ∧
      (∀ v, v ≠ i → Frame (Window (procTF v).toNat 208) (traceWith e sig b j).cpu.external c.cpu.external) ∧
      (∀ P : Addr → Prop, (∀ q, P q → BrkKeep i q) →
        Frame P (traceWith e sig b j).cpu.external c.cpu.external) ∧
      Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
      (∃ r, AnswerWords i (view (traceWith e sig b (j+1))) r c.cpu.external) := by
  have hb := p.boot
  have sl := i.isLt
  have fr : Frame (BrkKeep i) a.cpu.external c.cpu.external :=
    (r.frame.mono fun _ h => h.1).trans ((pz.frame.mono fun _ h => h.2).trans (mz.mem.mono fun _ h => h.2.2.2))
  have carry {P : Addr → Prop} (sub : ∀ q, P q → BrkKeep i q) :
      Frame P (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun q h => (sub q h).2.2.2).trans (fr.mono sub)
  have gb : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    ent.origin.guards.trans ((r.guards).trans
      ((pz.frame.mono fun _ h => ⟨(guardB h).1,(guardB h).2,h.input⟩).trans (mz.mem.mono fun _ h => h.input)))
  have role : Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    gb.mono fun _ h => .inr h
  have at0 : AtSchedule (view c) :=
    ⟨mz.pc.trans pz.pc,by rw [mz.regs,pz.sp],by rw [mz.regs,pz.tf],
      (mz.mem.load (by direct_bounds)).trans pz.ret⟩
  have words : AnswerWords i (view a) u.regs[6] c.cpu.external := by
    have atZ : AnswerWords i (view a) u.regs[6] z.ram := by
      intro t ht
      by_cases ax : t = 14
      · subst t
        have eq : cell (procTF i) 14 = raxCell i := (rax_field i).symm
        rw [ite_eq_left rfl,eq]
        exact pz.value
      · rw [ite_eq_right ax]
        refine (wordsU t ht).frame pz.frame fun q hq => ⟨(trapB ht ax hq).1,(trapB ht ax hq).2,?_⟩
        apply FsRun.Records.input
        have := cellByte i ht hq
        unfold FsRun.Records
        omega
    exact atZ.transfer mz.mem
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c :=
    (pre.map fun _ _ _ _ _ s => s.guarded hb.1).trans
      (vm.map fun _ _ _ _ edge h => (toEdge edge h).guarded hb.1)
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
    (show Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external a.cpu.external from
      fun q hq => (ent.frame q hq.input).trans (call.call.frame q hq.input).symm).trans
      (fr.mono fun q h => driverB h)
  obtain ⟨device,registered⟩ := dev.guarded hb call.covered guarded driver reg
  obtain ⟨owner,ch⟩ := src.user.system.channels
  have cs1 : Registry.ChannelState (traceWith e sig b) k owner :=
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,(call.pidRegistry pre ch).1,(call.pidRegistry pre ch).2⟩
  have cs2 := cs1.framed ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (MapEdge w e sig)) fun _ _ _ _ edge h =>
      ⟨toEdge edge h,(toEdge edge h).skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed (ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed) ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (MapEdge w e sig)) fun _ _ _ _ edge h =>
      ⟨toEdge edge h,(toEdge edge h).skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fileFrame : Frame Registry.fileBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    (TrapLanding.Debug.filesOfInputs ent.frame).trans
      (vm.fold (fun _ z => Frame Registry.fileBytes a.cpu.external z.cpu.external) (.refl _)
        fun _ _ _ _ prev edge h => prev.trans (toEdge edge h).files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields src.user.system.files src.user.system.balanced
    src.user.system.ends fileFrame sel.ready.present
  have tab : UserRun.TableFrame a c :=
    vm.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
      fun _ _ _ _ prev edge h => prev.trans (toEdge edge h).tables
  have tables : UserRun.TableFrame b c :=
    (pre.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables src.user)
      (fun _ _ _ _ prev _ s => prev.trans (PidStep.dispatch s).descriptors)).trans tab
  have mx : c.cpu.MXCSR = a.cpu.MXCSR :=
    vm.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl
      fun _ _ _ _ prev edge h => (toEdge edge h).mxcsr.trans prev
  have prior : UserRun.Prior sig l c :=
    vm.fold (UserRun.Prior sig) ent.conditions.prior fun _ _ _ _ _ edge h => (toEdge edge h).prior
  have conditions : UserRun.Conditions w sig l c := by
    refine ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨?_,?_,?_⟩,prior,tab.gdt ent.conditions.gdt⟩
    · rw [sel.kernel.ss]; rfl
    · rw [sel.kernel.ss]; rfl
    · rw [mx]; exact ent.conditions.mxcsr
  have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have io2 := BootLayout.resourcePidSpan hb.1 io.1 io.2 pre
  have ioC : DwordCompare.Write.Resources c.cpu.external :=
    vm.fold (fun _ z => DwordCompare.Write.Resources z.cpu.external) io2.1
      fun _ _ _ _ prev edge h => (toEdge edge h).resources hb.1 prev
  have rt : FsRun.RuntimeTables w c.cpu.external :=
    (FsRun.RuntimeTables.at_dispatch src.resources.tables ent).1.of_present
      (fr.mono fun q h => tableB h) sel.ready.present
  have keepR : Frame (BrkResource i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => resourceB h
  have shrink : ∀ v : Fin 16, Transport.live ProcessRun.lm c v →
      Transport.live ProcessRun.lm (traceWith e sig b j) v :=
    fun v live => FaultDispatch.RolesCut.Shrinks.frame role v live
  have resources : UserResources w c := by
    refine src.resources.transfer rt ioC (keepR.mono fun _ h => .inl h) dmac ?_ ?_
    · intro v live
      refine .inl ⟨shrink v live,?_⟩
      have f724 := field_nat v (off := 724) (by decide)
      have vl := v.isLt
      exact keepR.load ⟨by omega,by omega,fun q lo hi => .inr ⟨v,.inr (.inl ⟨by omega,by omega⟩)⟩⟩
    · intro v live
      by_cases same : v = i
      · subst v
        refine (pz.bounds (r.brk bb) ok).frame (mz.mem.mono fun q h => ?_)
        apply FsRun.Records.input
        unfold brkArea Window at h
        unfold FsRun.Records
        omega
      · exact (src.resources.brk v (shrink v live)).frame
          (keepR.mono fun q h => .inr ⟨v,.inr (.inr ⟨same,h⟩)⟩)
  have own : Frame (OwnWords i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => ownB h
  have peers : PeerState i c := by
    refine ⟨?_,?_,?_,?_⟩
    · refine (own.load ?_).trans src.peers.owned
      exact ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        exact .inl ⟨by omega,by omega⟩⟩
    · refine (own.load ?_).trans src.peers.mode
      have md := Schedule.mode_nat i
      exact ⟨by omega,by omega,fun q lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
    · have old := src.peers.active
      have f728 := field_nat i (off := 728) (by decide)
      have f736 := field_nat i (off := 736) (by decide)
      refine ⟨(own.load ?_).trans old.root,?_,old.fx.frame (own.mono fun q hq => ?_)⟩
      · exact ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩
      · rw [own.load ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩]
        exact old.fsLow
      · unfold FxState.Save.region Window at hq
        rw [FxState.slot_nat] at hq
        exact .inr (.inr (.inr hq))
    · intro v ne live
      obtain ⟨img,status⟩ := src.peers.peer v ne (shrink v live)
      have state : memLoad c.cpu.external (fieldAddr v 688) 32 =
          memLoad (traceWith e sig b j).cpu.external (fieldAddr v 688) 32 :=
        role.load (n := 32) (role_inside v (off := 688) (by decide) (by decide))
      exact RunGuardCold.survivorStatus (carry fun q h => contextB ne h) state img status
  refine ⟨⟨u.regs[6],⟨j+1,_,24,p,by decide,
      (pre.map fun _ _ _ _ _ s => pidTick b s).trans (vm.map fun _ _ _ _ _ h => toChk h),
      by omega⟩,
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,at0,⟨_,words⟩,?_,?_,sel,
    dc.ordinary ent.data,conditions,
    ⟨cs2.roles,⟨owner,cs2.channels⟩,files,bal,ends,tables,sel.memory,device,fixV⟩,registered,peers,
    resources⟩,role,fun v ne => carry fun _ h => tfB ne h,fun P sub => carry (P := P) sub,guarded,
    _,originalWords ent words⟩
  · rw [Schedule.current,current_load,same_current gb,src.user.current]
    exact (by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i
  · exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec src.user.runnable))

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip : Addr} {s : Fin 16} {x u : View} {v : Addr}

theorem pbrkReadyX {u z : View} (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (lo1 : j+1 ≤ k) (ent : AtDispatchEntry w e sig b j i ip k a)
    (vm : Span e sig (VmLog w e sig b) k a l c) (lo2 : k + 183 ≤ l)
    (sel : Selected w e i c) (dc : DataKept a c) (r : Started i 18 (view a) u)
    (wordsU : ∀ q, q < 22 → WordAt u.ram (cell (procTF i) q) (SysTransition.trapWord (view a).regs q))
    (pz : BrkPostedP i u (value i u) z) (mz : Matches z (view c)) :
    (∃ r, RunGuardCold.AnswerReady w e sig b (UserResources w) i r l c) ∧
      Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external ∧
      (∀ v, v ≠ i → Frame (Window (procTF v).toNat 208) (traceWith e sig b j).cpu.external c.cpu.external) ∧
      (∀ P : Addr → Prop, (∀ q, P q → BrkKeep i q) →
        Frame P (traceWith e sig b j).cpu.external c.cpu.external) ∧
      Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
      (∃ r, AnswerWords i (view (traceWith e sig b (j+1))) r c.cpu.external) := by
  have hb := p.boot
  have path : Span e sig (ReloadEvent w e sig) k a l c := vm.map fun _ _ _ _ _ h => h.step.1
  have fr : Frame (BrkKeep i) a.cpu.external c.cpu.external :=
    (r.frame.mono fun _ h => h.1).trans
      ((pz.frame.mono fun _ h => ⟨h.2.1,h.2.2.1,h.2.2.2⟩).trans (mz.mem.mono fun _ h => h.2.2.2))
  have carry {P : Addr → Prop} (sub : ∀ q, P q → BrkKeep i q) :
      Frame P (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun q h => (sub q h).2.2.2).trans (fr.mono sub)
  have gb : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    ent.origin.guards.trans ((r.guards).trans
      ((pz.frame.mono fun _ h => ⟨(guardB h).1,(guardB h).2,h.input⟩).trans (mz.mem.mono fun _ h => h.input)))
  have role : Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    gb.mono fun _ h => .inr h
  have at0 : AtSchedule (view c) :=
    ⟨mz.pc.trans pz.pc,by rw [mz.regs,pz.sp],by rw [mz.regs,pz.tf],
      (mz.mem.load (by direct_bounds)).trans pz.ret⟩
  have words : AnswerWords i (view a) (value i u) c.cpu.external := by
    have atZ : AnswerWords i (view a) (value i u) z.ram := by
      intro t ht
      by_cases ax : t = 14
      · subst t
        have eq : cell (procTF i) 14 = raxCell i := (rax_field i).symm
        rw [ite_eq_left rfl,eq]
        exact pz.value
      · rw [ite_eq_right ax]
        refine (wordsU t ht).frame pz.frame fun q hq => ⟨(trapB ht ax hq).1,(trapB ht ax hq).2,?_⟩
        apply FsRun.Records.input
        have := cellByte i ht hq
        unfold FsRun.Records
        omega
    exact atZ.transfer mz.mem
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c :=
    (pre.map fun _ _ _ _ _ s => s.guarded hb.1).trans
      (vm.map fun _ _ _ _ _ h =>
        RunService.GuardedCpu.cleanup hb.1 (.inl h.step.1) (RunService.FlagSkip.ofSafe h.safe))
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
    (show Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external a.cpu.external from
      fun q hq => (ent.frame q hq.input).trans (call.call.frame q hq.input).symm).trans
      (fr.mono fun q h => driverB h)
  obtain ⟨device,registered⟩ := dev.guarded hb call.covered guarded driver reg
  obtain ⟨owner,ch⟩ := src.user.system.channels
  have cs1 : Registry.ChannelState (traceWith e sig b) k owner :=
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,(call.pidRegistry pre ch).1,(call.pidRegistry pre ch).2⟩
  have cs2 := cs1.framed ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (VmLog w e sig b)) fun _ _ _ _ _ h => ⟨h,h.skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed (ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed) ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (VmLog w e sig b)) fun _ _ _ _ _ h => ⟨h,h.skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fileFrame : Frame Registry.fileBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    (TrapLanding.Debug.filesOfInputs ent.frame).trans
      (vm.fold (fun _ z => Frame Registry.fileBytes a.cpu.external z.cpu.external) (.refl _)
        fun _ _ _ _ prev _ h => prev.trans h.files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields src.user.system.files src.user.system.balanced
    src.user.system.ends fileFrame sel.ready.present
  have tab : UserRun.TableFrame a c := ReloadEvent.tables path
  have tables : UserRun.TableFrame b c :=
    (pre.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables src.user)
      (fun _ _ _ _ prev _ s => prev.trans (PidStep.dispatch s).descriptors)).trans tab
  have mx : c.cpu.MXCSR = a.cpu.MXCSR :=
    vm.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ h => h.mxcsr.trans prev
  have conditions : UserRun.Conditions w sig l c := by
    refine ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨?_,?_,?_⟩,
      ReloadEvent.priorBlock path ent.conditions.prior,tab.gdt ent.conditions.gdt⟩
    · rw [sel.kernel.ss]; rfl
    · rw [sel.kernel.ss]; rfl
    · rw [mx]; exact ent.conditions.mxcsr
  have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have io2 := BootLayout.resourcePidSpan hb.1 io.1 io.2 pre
  have io3 := Schedule.resourceCleanup hb.1 io2.1 io2.2
    (vm.map fun _ _ _ _ _ h => .inl h.step.1)
  have rt : FsRun.RuntimeTables w c.cpu.external :=
    (FsRun.RuntimeTables.at_dispatch src.resources.tables ent).1.of_present
      (fr.mono fun q h => tableB h) sel.ready.present
  have keepR : Frame (BrkResource i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => resourceB h
  have shrink : ∀ v : Fin 16, Transport.live ProcessRun.lm c v →
      Transport.live ProcessRun.lm (traceWith e sig b j) v :=
    fun v live => FaultDispatch.RolesCut.Shrinks.frame role v live
  have resources : UserResources w c := by
    refine src.resources.transfer rt io3.1 (keepR.mono fun _ h => .inl h) io3.2 ?_ ?_
    · intro v live
      refine .inl ⟨shrink v live,?_⟩
      have f724 := field_nat v (off := 724) (by decide)
      have vl := v.isLt
      exact keepR.load ⟨by omega,by omega,fun q lo hi => .inr ⟨v,.inr (.inl ⟨by omega,by omega⟩)⟩⟩
    · intro v live
      by_cases same : v = i
      · subst v
        refine pz.bounds.frame (mz.mem.mono fun q h => ?_)
        apply FsRun.Records.input
        have sl := i.isLt
        unfold brkArea Window at h
        unfold FsRun.Records
        omega
      · exact (src.resources.brk v (shrink v live)).frame
          (keepR.mono fun q h => .inr ⟨v,.inr (.inr ⟨same,h⟩)⟩)
  have own : Frame (OwnWords i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => ownB h
  have peers : PeerState i c := by
    have sl := i.isLt
    refine ⟨?_,?_,?_,?_⟩
    · refine (own.load ?_).trans src.peers.owned
      exact ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        exact .inl ⟨by omega,by omega⟩⟩
    · refine (own.load ?_).trans src.peers.mode
      have md := Schedule.mode_nat i
      exact ⟨by omega,by omega,fun q lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
    · have old := src.peers.active
      have f728 := field_nat i (off := 728) (by decide)
      have f736 := field_nat i (off := 736) (by decide)
      refine ⟨(own.load ?_).trans old.root,?_,old.fx.frame (own.mono fun q hq => ?_)⟩
      · exact ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩
      · rw [own.load ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩]
        exact old.fsLow
      · unfold FxState.Save.region Window at hq
        rw [FxState.slot_nat] at hq
        exact .inr (.inr (.inr hq))
    · intro v ne live
      obtain ⟨img,status⟩ := src.peers.peer v ne (shrink v live)
      have state : memLoad c.cpu.external (fieldAddr v 688) 32 =
          memLoad (traceWith e sig b j).cpu.external (fieldAddr v 688) 32 :=
        role.load (n := 32) (role_inside v (off := 688) (by decide) (by decide))
      exact RunGuardCold.survivorStatus (carry fun q h => contextB ne h) state img status
  have pos : 0 < 183 := by decide
  refine ⟨⟨value i u,⟨j+1,_,183,p,pos,
      (pre.map fun _ _ _ _ _ s => pidTick b s).trans (vm.map fun _ _ _ _ _ h => h.step.2),
      by omega⟩,
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,at0,⟨_,words⟩,?_,?_,sel,
    dc.ordinary ent.data,conditions,
    ⟨cs2.roles,⟨owner,cs2.channels⟩,files,bal,ends,tables,sel.memory,device,fixV⟩,registered,peers,
    resources⟩,role,fun v ne => carry fun _ h => tfB ne h,fun P sub => carry (P := P) sub,guarded,
    _,originalWords ent words⟩
  · rw [Schedule.current,current_load,same_current gb,src.user.current]
    exact (by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i
  · exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec src.user.runnable))

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip v : Addr}

theorem pmunmapReadyX (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (lo1 : j+1 ≤ k) (ent : AtDispatchEntry w e sig b j i ip k a)
    (vm : Span e sig (VmLog w e sig b) k a l c) (lo2 : k + 183 ≤ l)
    (sel : Selected w e i c) (data : DataKept a c)
    (um : UnmappedAtSchedule i (view a) v (view c))
    (words : AnswerWords i (view a) v c.cpu.external)
    (gb : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external)
    (prior : UserRun.Prior sig k a → UserRun.Prior sig l c) (tab : UserRun.TableFrame a c) :
    RunGuardCold.AnswerReady w e sig b (UserResources w) i v l c ∧
      Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external ∧
      (∀ u, u ≠ i → Frame (Window (procTF u).toNat 208) (traceWith e sig b j).cpu.external c.cpu.external) ∧
      (∀ P : Addr → Prop, (∀ q, P q → OutsideCall i q ∧ Unmap.safe i q ∧ offResult i q ∧ Inputs q) →
        Frame P (traceWith e sig b j).cpu.external c.cpu.external) ∧
      Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
      (∃ r, AnswerWords i (view (traceWith e sig b (j+1))) r c.cpu.external) := by
  have hb := p.boot
  have pos : 0 < 183 := by decide
  have role : Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    gb.mono fun _ h => .inr h
  have carry {P : Addr → Prop} (sub : ∀ q, P q → OutsideCall i q ∧ Unmap.safe i q ∧
      offResult i q ∧ Inputs q) :
      Frame P (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun q h => (sub q h).2.2.2).trans (um.frame.mono sub)
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c :=
    (pre.map fun _ _ _ _ _ s => s.guarded hb.1).trans
      (vm.map fun _ _ _ _ _ h =>
        RunService.GuardedCpu.cleanup hb.1 (.inl h.step.1) (RunService.FlagSkip.ofSafe h.safe))
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
    (show Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external a.cpu.external from
      fun q hq => (ent.frame q hq.input).trans (call.call.frame q hq.input).symm).trans
      (um.frame.mono fun q h => driverKept h)
  obtain ⟨device,registered⟩ := dev.guarded hb call.covered guarded driver reg
  obtain ⟨owner,ch⟩ := src.user.system.channels
  have cs1 : Registry.ChannelState (traceWith e sig b) k owner :=
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,(call.pidRegistry pre ch).1,(call.pidRegistry pre ch).2⟩
  have cs2 := cs1.framed ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (VmLog w e sig b)) fun _ _ _ _ _ h => ⟨h,h.skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed (ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed) ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (VmLog w e sig b)) fun _ _ _ _ _ h => ⟨h,h.skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fileFrame : Frame Registry.fileBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    (TrapLanding.Debug.filesOfInputs ent.frame).trans
      (vm.fold (fun _ z => Frame Registry.fileBytes a.cpu.external z.cpu.external) (.refl _)
        fun _ _ _ _ prev _ h => prev.trans h.files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields src.user.system.files src.user.system.balanced
    src.user.system.ends fileFrame sel.ready.present
  have tables : UserRun.TableFrame b c :=
    (pre.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables src.user)
      (fun _ _ _ _ prev _ s => prev.trans (PidStep.dispatch s).descriptors)).trans tab
  have mx : c.cpu.MXCSR = a.cpu.MXCSR :=
    vm.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ h => h.mxcsr.trans prev
  have conditions : UserRun.Conditions w sig l c := by
    refine ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨?_,?_,?_⟩,prior ent.conditions.prior,
      tab.gdt ent.conditions.gdt⟩
    · rw [sel.kernel.ss]; rfl
    · rw [sel.kernel.ss]; rfl
    · rw [mx]; exact ent.conditions.mxcsr
  have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have io2 := BootLayout.resourcePidSpan hb.1 io.1 io.2 pre
  have io3 := Schedule.resourceCleanup hb.1 io2.1 io2.2
    (vm.map fun _ _ _ _ _ h => .inl h.step.1)
  have rt : FsRun.RuntimeTables w c.cpu.external :=
    (FsRun.RuntimeTables.at_dispatch src.resources.tables ent).1.of_present
      (um.frame.mono fun q h => tableKept h) sel.ready.present
  have resources : UserResources w c :=
    src.resources.keep rt io3 (carry fun q h => resourceKept h)
  have own : Frame (OwnWords i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => ownKept h
  have peers : PeerState i c := by
    have sl := i.isLt
    refine ⟨?_,?_,?_,?_⟩
    · refine (own.load ?_).trans src.peers.owned
      exact ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        exact .inl ⟨by omega,by omega⟩⟩
    · refine (own.load ?_).trans src.peers.mode
      have md := Schedule.mode_nat i
      exact ⟨by omega,by omega,fun q lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
    · have old := src.peers.active
      have f728 := field_nat i (off := 728) (by decide)
      have f736 := field_nat i (off := 736) (by decide)
      refine ⟨(own.load ?_).trans old.root,?_,old.fx.frame (own.mono fun q hq => ?_)⟩
      · exact ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩
      · rw [own.load ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩]
        exact old.fsLow
      · unfold FxState.Save.region Window at hq
        rw [FxState.slot_nat] at hq
        exact .inr (.inr (.inr hq))
    · intro u ne live
      have liveJ := FaultDispatch.RolesCut.Shrinks.frame role u live
      obtain ⟨img,status⟩ := src.peers.peer u ne liveJ
      have state : memLoad c.cpu.external (fieldAddr u 688) 32 =
          memLoad (traceWith e sig b j).cpu.external (fieldAddr u 688) 32 :=
        role.load (n := 32) (role_inside u (off := 688) (by decide) (by decide))
      exact RunGuardCold.survivorStatus (carry fun q h => contextKept ne h) state img status
  refine ⟨⟨⟨j+1,_,183,p,pos,
      (pre.map fun _ _ _ _ _ s => pidTick b s).trans (vm.map fun _ _ _ _ _ h => h.step.2),
      by omega⟩,
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,um.toAtSchedule,⟨_,words⟩,?_,?_,sel,
    data.ordinary ent.data,conditions,
    ⟨cs2.roles,⟨owner,cs2.channels⟩,files,bal,ends,tables,sel.memory,device,fixV⟩,registered,peers,
    resources⟩,role,fun u ne => carry fun _ h => tfKept ne h,fun P sub => carry (P := P) sub,guarded,
    _,originalWords ent words⟩
  · rw [Schedule.current,current_load,same_current gb,src.user.current]
    exact (by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i
  · exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec src.user.runnable))

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip : Addr}

theorem pmmapReadyX {T : Check} {u z : View} {v : Addr}
    (toEdge : ∀ {t : Nat} {x y : PlatformState} {o : StepObs},
      Edge e sig t x y o → T t x y o → MapEdge w e sig t x y o)
    (toChk : ∀ {t : Nat} {x y : PlatformState} {o : StepObs},
      T t x y o → CheckedTick w e sig b t x y o)
    (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (lo1 : j+1 ≤ k) (ent : AtDispatchEntry w e sig b j i ip k a)
    (vm : Span e sig T k a l c) (lo2 : k + 22 ≤ l)
    (sel : Selected w e i c) (dc : DataKept a c) (dmac : FlowCert.DmaBacked c.cpu.external)
    (r : Started i 19 (view a) u)
    (wordsU : ∀ q, q < 22 → WordAt u.ram (cell (procTF i) q) (SysTransition.trapWord (view a).regs q))
    (pz : MmapPosted i u v z) (mz : Matches z (view c))
    (bb : BrkBounds a.cpu.external i) :
    (∃ r, RunGuardCold.AnswerReady w e sig b (UserResources w) i r l c) ∧
      Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external ∧
      (∀ v, v ≠ i → Frame (Window (procTF v).toNat 208) (traceWith e sig b j).cpu.external c.cpu.external) ∧
      (∀ P : Addr → Prop, (∀ q, P q → BrkKeep i q) →
        Frame P (traceWith e sig b j).cpu.external c.cpu.external) ∧
      Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
      (∃ r, AnswerWords i (view (traceWith e sig b (j+1))) r c.cpu.external) := by
  have hb := p.boot
  have sl := i.isLt
  have fr : Frame (BrkKeep i) a.cpu.external c.cpu.external :=
    (r.frame.mono fun _ h => h.1).trans ((pz.frame.mono fun _ h => h.2).trans (mz.mem.mono fun _ h => h.2.2.2))
  have carry {P : Addr → Prop} (sub : ∀ q, P q → BrkKeep i q) :
      Frame P (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun q h => (sub q h).2.2.2).trans (fr.mono sub)
  have gb : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    ent.origin.guards.trans ((r.guards).trans
      ((pz.frame.mono fun _ h => ⟨(guardB h).1,(guardB h).2,h.input⟩).trans (mz.mem.mono fun _ h => h.input)))
  have role : Frame RoleBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    gb.mono fun _ h => .inr h
  have at0 : AtSchedule (view c) :=
    ⟨mz.pc.trans pz.pc,by rw [mz.regs,pz.sp],by rw [mz.regs,pz.tf],
      (mz.mem.load (by direct_bounds)).trans pz.ret⟩
  have words : AnswerWords i (view a) v c.cpu.external := by
    have atZ : AnswerWords i (view a) v z.ram := by
      intro t ht
      by_cases ax : t = 14
      · subst t
        have eq : cell (procTF i) 14 = raxCell i := (rax_field i).symm
        rw [ite_eq_left rfl,eq]
        exact pz.value
      · rw [ite_eq_right ax]
        refine (wordsU t ht).frame pz.frame fun q hq => ⟨(trapB ht ax hq).1,(trapB ht ax hq).2,?_⟩
        apply FsRun.Records.input
        have := cellByte i ht hq
        unfold FsRun.Records
        omega
    exact atZ.transfer mz.mem
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c :=
    (pre.map fun _ _ _ _ _ s => s.guarded hb.1).trans
      (vm.map fun _ _ _ _ edge h => (toEdge edge h).guarded hb.1)
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
    (show Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external a.cpu.external from
      fun q hq => (ent.frame q hq.input).trans (call.call.frame q hq.input).symm).trans
      (fr.mono fun q h => driverB h)
  obtain ⟨device,registered⟩ := dev.guarded hb call.covered guarded driver reg
  obtain ⟨owner,ch⟩ := src.user.system.channels
  have cs1 : Registry.ChannelState (traceWith e sig b) k owner :=
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,(call.pidRegistry pre ch).1,(call.pidRegistry pre ch).2⟩
  have cs2 := cs1.framed ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (MapEdge w e sig)) fun _ _ _ _ edge h =>
      ⟨toEdge edge h,(toEdge edge h).skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed (ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed) ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ ent.state ent.covered
    (vm.map (Q := Registry.PC.protect (MapEdge w e sig)) fun _ _ _ _ edge h =>
      ⟨toEdge edge h,(toEdge edge h).skip⟩)
    (fun h => ⟨h.roles,h.files⟩)
  have fileFrame : Frame Registry.fileBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    (TrapLanding.Debug.filesOfInputs ent.frame).trans
      (vm.fold (fun _ z => Frame Registry.fileBytes a.cpu.external z.cpu.external) (.refl _)
        fun _ _ _ _ prev edge h => prev.trans (toEdge edge h).files)
  obtain ⟨files,bal,ends,_⟩ := FsRun.file_fields src.user.system.files src.user.system.balanced
    src.user.system.ends fileFrame sel.ready.present
  have tab : UserRun.TableFrame a c :=
    vm.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
      fun _ _ _ _ prev edge h => prev.trans (toEdge edge h).tables
  have tables : UserRun.TableFrame b c :=
    (pre.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables src.user)
      (fun _ _ _ _ prev _ s => prev.trans (PidStep.dispatch s).descriptors)).trans tab
  have mx : c.cpu.MXCSR = a.cpu.MXCSR :=
    vm.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl
      fun _ _ _ _ prev edge h => (toEdge edge h).mxcsr.trans prev
  have prior : UserRun.Prior sig l c :=
    vm.fold (UserRun.Prior sig) ent.conditions.prior fun _ _ _ _ _ edge h => (toEdge edge h).prior
  have conditions : UserRun.Conditions w sig l c := by
    refine ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨?_,?_,?_⟩,prior,tab.gdt ent.conditions.gdt⟩
    · rw [sel.kernel.ss]; rfl
    · rw [sel.kernel.ss]; rfl
    · rw [mx]; exact ent.conditions.mxcsr
  have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have io2 := BootLayout.resourcePidSpan hb.1 io.1 io.2 pre
  have ioC : DwordCompare.Write.Resources c.cpu.external :=
    vm.fold (fun _ z => DwordCompare.Write.Resources z.cpu.external) io2.1
      fun _ _ _ _ prev edge h => (toEdge edge h).resources hb.1 prev
  have rt : FsRun.RuntimeTables w c.cpu.external :=
    (FsRun.RuntimeTables.at_dispatch src.resources.tables ent).1.of_present
      (fr.mono fun q h => tableB h) sel.ready.present
  have keepR : Frame (BrkResource i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => resourceB h
  have shrink : ∀ v : Fin 16, Transport.live ProcessRun.lm c v →
      Transport.live ProcessRun.lm (traceWith e sig b j) v :=
    fun v live => FaultDispatch.RolesCut.Shrinks.frame role v live
  have resources : UserResources w c := by
    refine src.resources.transfer rt ioC (keepR.mono fun _ h => .inl h) dmac ?_ ?_
    · intro v live
      refine .inl ⟨shrink v live,?_⟩
      have f724 := field_nat v (off := 724) (by decide)
      have vl := v.isLt
      exact keepR.load ⟨by omega,by omega,fun q lo hi => .inr ⟨v,.inr (.inl ⟨by omega,by omega⟩)⟩⟩
    · intro v live
      by_cases same : v = i
      · subst v
        refine ((r.brk bb).frame pz.brk).frame (mz.mem.mono fun q h => ?_)
        apply FsRun.Records.input
        unfold brkArea Window at h
        unfold FsRun.Records
        omega
      · exact (src.resources.brk v (shrink v live)).frame
          (keepR.mono fun q h => .inr ⟨v,.inr (.inr ⟨same,h⟩)⟩)
  have own : Frame (OwnWords i) (traceWith e sig b j).cpu.external c.cpu.external :=
    carry fun q h => ownB h
  have peers : PeerState i c := by
    refine ⟨?_,?_,?_,?_⟩
    · refine (own.load ?_).trans src.peers.owned
      exact ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        exact .inl ⟨by omega,by omega⟩⟩
    · refine (own.load ?_).trans src.peers.mode
      have md := Schedule.mode_nat i
      exact ⟨by omega,by omega,fun q lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
    · have old := src.peers.active
      have f728 := field_nat i (off := 728) (by decide)
      have f736 := field_nat i (off := 736) (by decide)
      refine ⟨(own.load ?_).trans old.root,?_,old.fx.frame (own.mono fun q hq => ?_)⟩
      · exact ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩
      · rw [own.load ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ⟨by omega,by omega⟩))⟩]
        exact old.fsLow
      · unfold FxState.Save.region Window at hq
        rw [FxState.slot_nat] at hq
        exact .inr (.inr (.inr hq))
    · intro v ne live
      obtain ⟨img,status⟩ := src.peers.peer v ne (shrink v live)
      have state : memLoad c.cpu.external (fieldAddr v 688) 32 =
          memLoad (traceWith e sig b j).cpu.external (fieldAddr v 688) 32 :=
        role.load (n := 32) (role_inside v (off := 688) (by decide) (by decide))
      exact RunGuardCold.survivorStatus (carry fun q h => contextB ne h) state img status
  refine ⟨⟨v,⟨j+1,_,22,p,by decide,
      (pre.map fun _ _ _ _ _ s => pidTick b s).trans (vm.map fun _ _ _ _ _ h => toChk h),
      by omega⟩,
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,at0,⟨_,words⟩,?_,?_,sel,
    dc.ordinary ent.data,conditions,
    ⟨cs2.roles,⟨owner,cs2.channels⟩,files,bal,ends,tables,sel.memory,device,fixV⟩,registered,peers,
    resources⟩,role,fun v ne => carry fun _ h => tfB ne h,fun P sub => carry (P := P) sub,guarded,
    _,originalWords ent words⟩
  · rw [Schedule.current,current_load,same_current gb,src.user.current]
    exact (by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i
  · exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec src.user.runnable))

end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
