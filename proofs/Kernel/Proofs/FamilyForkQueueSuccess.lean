import Kernel.Proofs.FamilyForkSuccessReady
import Kernel.Proofs.AssemblyDormantFds
import Kernel.Proofs.FamilyForkCopySavedWords
import Kernel.Proofs.FamilyForkHandoff
import Kernel.Proofs.FamilyForkSuccess
import Kernel.Proofs.FamilyForkSuccessFacts
import Kernel.Proofs.FamilyForkSuccessState
import Kernel.Proofs.FamilyForkSuccessWords
import Kernel.Proofs.FamilyForkTameFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall
  ForkNM ForkScratch SuccNM SuccScratch OfileRefs trapWord slotNum)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k n l : Nat} {i : Fin 16} {ip : Addr} {rs : Regs}

theorem forkSuccessReady (p : Assembly.Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip)
    (dormant : NetRun.DenialVisit.DormantFds (traceWith e sig b k).cpu.external)
    {f x d : PlatformState} {h l' : Nat} {c : Fin 16}
    (route : ∃ k' a l0 d0,
      Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a ∧
      AtDispatchEntry w e sig b k i ip k' a ∧ Span e sig (FStep w e sig) k' a h x ∧
      Span e sig (FStep w e sig) h x l0 d0 ∧ Span e sig (PrepP w e sig i) l0 d0 l f)
    (fa : ForkWithTrapWords w e sig b k i h x)
    (userF : Frame (ForkNM i) (traceWith e sig b k).cpu.external f.cpu.external)
    (pn : i ≠ 0) (free : memLoad x.cpu.external (fieldAddr c 688) 32 = 0)
    (selF : Selected w e i f) (dF : DataKept x f) (mxF : f.cpu.MXCSR = x.cpu.MXCSR)
    (copy : CopySource (view x).regs i c (view f)) (fres : ForkResources i f.cpu.external)
    (ok : Direct.UserImage.acceptable (copyRam f.cpu.external) i c)
    (savedF : ∀ t, t < 22 → WordAt f.cpu.external (cell (procTF i) t)
      (trapWord (view (traceWith e sig b (k+1))).regs t))
    (cspan : Span e sig (SuccessTameTick w e sig b i c (NetRun.pidCounter f)) l f l' d)
    (lo : l < l') (sel : Selected w e i d) (dma : FlowCert.DmaBacked d.cpu.external)
    (dd : DataKept f d) (live : ForkLive w (view x).regs i c (view f) (view d))
    (stages : ChosenStages w (view x).regs i c (view f) (view d)) :
    RunGuardCold.AnswerReady w e sig b (UserResources w) i
      ((memLoad f.cpu.external 0x20d1f4 32).setWidth 64) l' d ∧
    PendingKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
    (∀ v, v ≠ i → SlotModel.Schedule.stateWord (traceWith e sig b k).cpu.external v = 1 →
      SlotModel.Schedule.stateWord d.cpu.external v = 1) ∧
    Frame (SuccNM i c) (traceWith e sig b k).cpu.external d.cpu.external ∧
    SysTransition.AnswerWords i (view (traceWith e sig b (k+1)))
      ((memLoad f.cpu.external 0x20d1f4 32).setWidth 64) d.cpu.external := by
  have hb := p.boot
  have hw := call.call.landed.world
  have he := call.env
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨k',a,l0,d0,pre,ent,hspan,sspan,pspan⟩ := route
  have atS := live.schedule
  have mx := (successFrames cspan).2
  have diff := copy.pre.diff
  have big := copy.pre.big
  have eqx := fa.state
  subst eqx
  have dz : c ≠ 0 := fun eq => by rw [eq] at big; exact absurd big (by decide)
  have hc := c.isLt
  have hi := i.isLt
  have dc : i.val ≠ c.val := fun e => diff (Fin.ext e)
  obtain ⟨frU,mem,toM,fromM⟩ := successUserFrame userF live ok
  have scanned : Span e sig (FStep w e sig) k' a l0 d0 := hspan.trans sspan
  have body : Span e sig (RunGuardCold.ParkTick w e sig b) k' a l' d :=
    ((scanned.map fun _ _ _ _ _ g => FStep.park hw g).trans
      (pspan.map fun _ _ _ _ edge g => g.park he hw edge b)).trans
      (cspan.map fun _ _ _ _ _ g => g.park)
  have kle : k+1 ≤ k' := spanLe pre
  have kle2 : k' ≤ l' := spanLe body
  have one := scanned.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
    fun _ _ _ _ prev edge g => prev.trans
      (UserRun.TableFrame.block (.snoc (.zero _ _) edge g.altered.kernel))
  have two := pspan.fold (fun _ z => UserRun.TableFrame a z) one
    fun _ _ _ _ prev edge g => prev.trans (by
      rcases g with g | g
      · exact UserRun.TableFrame.block (.snoc (.zero _ _) edge g.altered.kernel)
      · exact g.1.1.descriptors)
  have descAD : UserRun.TableFrame a d :=
    cspan.fold (fun _ z => UserRun.TableFrame a z) two fun _ _ _ _ prev _ g => prev.trans g.descriptors
  have prior : UserRun.Prior sig l' d := by
    have hit := cspan.fold (fun u z => u = l ∨ UserRun.Prior sig u z) (.inl rfl)
      fun _ _ _ _ _ _ g => .inr g.prior
    rcases hit with eq | pr
    · omega
    · exact pr
  have mxD : FxState.ValidMXCSR d.cpu.MXCSR := by
    rw [mx,mxF]
    exact fa.conditions.mxcsr
  have tabF : Frame FsRun.TableBytes (traceWith e sig b k).cpu.external f.cpu.external :=
    userF.mono fun q hq => ⟨hq.records.input,hq.call i,SysTransition.scratch_tables q hq⟩
  have rtF := src.resources.tables.of_present tabF selF.ready.present
  have rolesKH : Frame RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b h).cpu.external := fa.frame.guards.mono fun _ hp => .inr hp
  have cState : memLoad (traceWith e sig b k).cpu.external (fieldAddr c 688) 32 = 0 :=
    (rolesKH.load (n := 32) (role_inside c (off := 688) (by decide) (by decide))).symm.trans free
  have fdIn (v : Fin 16) (vc : v ≠ i) (fd : Fin 32) :
      Inside (ForkNM i) (Transport.fdAddr FsRun.lm v fd) 4 := by
    have dv : v.val ≠ i.val := fun e => vc (Fin.ext e)
    have := v.isLt
    have := fd.isLt
    rw [Registry.fd_address]
    change Inside (ForkNM i) (BitVec.ofNat 64 (0x20d210 + 912 * v.val + (776 + 4 * fd.val))) 4
    unfold Inside
    rw [addr_nat (by omega)]
    refine ⟨by omega,by omega,fun q lo hi => ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,?_⟩⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      by_cases h' : i.val ≤ v.val <;> omega
    · rintro (hs | hr)
      · unfold Window at hs
        omega
      · have := SysTransition.region_nat i hr
        by_cases h' : i.val ≤ v.val <;> omega
  have emptyF : ∀ fd, (ramReadU16 f.cpu.external (fdAddr FsRun.lm c fd)).toNat = 0 := by
    intro fd
    have w32 := LoaderSpan.word32 userF _ fun j hj => (fdIn c (Ne.symm diff) fd).byte j hj
    rw [FsRun.fd_low,w32,← FsRun.fd_low]
    exact dormant c (.inl cState) fd
  have rtD := successRuntimeAt rtF stages sel.ready.present emptyF
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,_⟩ := call.pidRegistry pre ch
  have rolesL := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨hit.2.2.1,hit.2.2.2.1⟩) rolesK
  obtain ⟨_,atD,ticksD⟩ := body.traced ent.state ent.covered
  have preSteps := (pre.traced (b₀ := b) rfl call.covered).2.2
  have used : ∀ t, k ≤ t → t < l' → ∀ q : Fin 4,
      ramReadU32 (traceWith e sig b (t+1)).cpu.external (pipeAddr FsRun.lm q.val) =
        ramReadU32 (traceWith e sig b t).cpu.external (pipeAddr FsRun.lm q.val) := by
    intro t lo hi q
    by_cases ek : t = k
    · subst ek
      have area := Registry.pipe_inside ⟨q.val,by omega⟩
      exact LoaderSpan.word32 (call.call.frame.mono fun z hz => (fileBytes_records hz).input) _
        (fun j hj => area.byte j (by omega))
    by_cases ep : t < k'
    · exact (FsRun.ChannelEdge.of_frame (preSteps t (by omega) ep).skip
        (preSteps t (by omega) ep).files).used q
    · exact (ticksD t (by omega) hi).2.2.2.2.2.used q
  have skip : ∀ t, k < t → t < l' →
      (traceWith e sig b t).cpu.RIP ≠ FsRun.lm.execCloexecPc := by
    intro t lo hi
    by_cases ep : t < k'
    · exact (preSteps t (by omega) ep).skip
    · exact (ticksD t (by omega) hi).2.2.2.2.2.skip
  subst atD
  have prior' : ∀ q, q ≠ c → Transport.live FsRun.lm (traceWith e sig b l') q →
      Transport.live FsRun.lm (traceWith e sig b k) q := by
    intro q qc live'
    have st := SysTransition.SuccNM.state frU qc
    have eqf : field (traceWith e sig b k) q lm.procStateOff =
        field (traceWith e sig b l') q lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((field_load _ q (off := 688) (by decide)).symm.trans
        (st.symm.trans (field_load _ q (off := 688) (by decide))))
    unfold field at eqf
    unfold Transport.live at live' ⊢
    first | (rw [eqf]; exact live') | (rw [← eqf]; exact live')
  have copied : ∀ fd, FsRun.number (traceWith e sig b l').cpu.external c fd ≠ 0 →
      ramReadU32 (traceWith e sig b l').cpu.external (fdAddr FsRun.lm c fd) =
        ramReadU32 (traceWith e sig b k).cpu.external (fdAddr FsRun.lm i fd) ∧
      ¬ FsRun.marked (ramReadU32 (traceWith e sig b k).cpu.external (fdAddr FsRun.lm i fd)) := by
    intro fd nz
    have eE := (chosenEntries live c fd).1 ok
    rw [ite_eq_left rfl] at eE
    obtain ⟨w1,clean⟩ := Direct.FsRecovery.inheritedWords eE nz
    have wp : ramReadU32 f.cpu.external (fdAddr FsRun.lm i fd) =
        ramReadU32 (traceWith e sig b k).cpu.external (fdAddr FsRun.lm i fd) := by
      apply LoaderSpan.word32 userF
      intro j hj
      have := fd.isLt
      rw [Registry.fd_address]
      change ForkNM i (BitVec.ofNat 64 (0x20d210 + 912 * i.val + (776 + 4 * fd.val)) +
        BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add]
      have an := addr_nat (n := 0x20d210 + 912 * i.val + (776 + 4 * fd.val) + j) (by omega)
      refine ⟨Workspace.input (.inl ⟨by rw [an]; omega,by rw [an]; omega⟩),?_,?_⟩
      · unfold OutsideCall OutsideTF Window
        rw [procTF_nat,an]
        omega
      · rintro (hs | hr)
        · unfold Window at hs
          rw [an] at hs
          omega
        · have rn := SysTransition.region_nat i hr
          rw [an] at rn
          omega
    have c2 : ramReadU32 (traceWith e sig b k).cpu.external (fdAddr FsRun.lm i fd) &&& 0x20000 = 0 := by
      rw [← wp]
      exact clean
    refine ⟨w1.trans wp,fun hm => ?_⟩
    unfold FsRun.marked at hm
    rw [c2] at hm
    exact absurd hm (by decide)
  have chL : FsRun.Channels (traceWith e sig b) l' owner :=
    FsRun.forkChannels2 ch src.user.cpu.ready.slot.user.cpl
      ⟨k,Nat.le_refl _,src.user.cpu.ready.slot.user.cpl⟩ (by omega) used skip rolesL rtD pn dz
      (.inl ent.origin.runnable) prior' (fun q fd ne => successOthers frU ne fd) copied
      (fun nn nz le => successFiles frU nn nz le)
  have inside : BlockFrame.Interior (traceWith e sig b) k l' := by
    intro t lo hi
    by_cases early : t < k'
    · have hit := (pre.traced rfl call.covered).2.2 t lo early
      rw [(hit.tick b).kernel]
      decide
    have hit := (body.traced ent.state ent.covered).2.2 t (by omega) hi
    rw [hit.1.1.kernel]
    decide
  have fixL := ProcessDescriptors.Fixed.fork src.user.system.fixed
    ⟨k,Nat.le_refl _,src.user.cpu.ready.slot.user.cpl⟩ (by omega) inside used rtD (c := c) (p := i)
    (ProcessDescriptors.not_live_of_word cState (by decide) (by decide)) big
    (fun q fd ne => successOthers frU ne fd) (fun nn nz le => successFiles frU nn nz le) copied
  have driver := successDriver frU call.call.frame
  obtain ⟨common,reg,cond⟩ := routeFactsGiven (base := b) hb src chk call pre ent body sel driver
    descAD prior mxD rtD ⟨owner,chL⟩ fixL
  have start := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have ioA := (BootLayout.resourcePidSpan hw start.1 start.2 pre).1
  have present : Direct.HighCert.Backing a.cpu.external (traceWith e sig b l').cpu.external :=
    body.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ h => h)
      fun _ _ _ _ prev edge hit q hq =>
        SlotModel.HighCert.replayPresent edge hit.2.2.2.2.1.log q (prev q hq)
  have back : Frame Inputs a.cpu.external (traceWith e sig b k).cpu.external :=
    fun q hq => (ent.frame q hq).symm
  have lowKeep (q : Addr) (lo : 0x20d000 ≤ q.toNat) (hi' : q.toNat < 0x20d1f4) :
      SuccNM i c q := by
    refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_,
      SysTransition.succ_off_records (by omega) (by omega) (by omega) (by omega)
        (SysTransition.refs_below (by omega)) (by omega)⟩
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have layout : Frame SlotModel.DwordCompare.Write.layoutByte a.cpu.external
      (traceWith e sig b l').cpu.external := by
    intro q hq
    have rg : 0x20d008 ≤ q.toNat ∧ q.toNat < 0x20d1a0 := by
      rcases hq with h' | h' <;>
        first
        | (unfold Window at h'; omega)
        | (unfold Direct.UserMap.layoutArea Window at h'; omega)
    have k' := lowKeep q (by omega) (by omega)
    exact (frU q k').trans (back q k'.1)
  have io := ioA.keep layout fun q _ hq => present q hq
  have rootF : Frame (Direct.Window 0x20d010 8) (traceWith e sig b k).cpu.external
      (traceWith e sig b l').cpu.external :=
    frU.mono fun q hq => by unfold Direct.Window at hq; exact lowKeep q (by omega) (by omega)
  obtain ⟨child,vm,_,_⟩ := chosenImage selF copy ok live
  have brkF : UserAlloc.BrkBounds f.cpu.external i :=
    (src.resources.brk i (.inl ent.origin.runnable)).frame (userF.mono fun q hq => by
      unfold UserAlloc.brkArea Window at hq
      refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,?_⟩
      · unfold OutsideCall OutsideTF Window
        rw [procTF_nat]
        omega
      · rintro (hs | hr)
        · unfold Window at hs
          omega
        · have := SysTransition.region_nat i hr
          omega)
  have recKeep (v : Fin 16) (vc : v ≠ c)
      (q : Addr) (hq : 0x20d210 + 912*v.val + 688 ≤ q.toNat ∧ q.toNat < 0x20d210 + 912*v.val + 768) :
      SuccNM i c q := by
    have dv : v.val ≠ c.val := fun e => vc (Fin.ext e)
    have := v.isLt
    refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,
      SysTransition.succ_off_records (by omega) (by omega)
        (by by_cases h' : v.val ≤ c.val <;> omega) (by omega) (SysTransition.refs_below (by omega))
        (by by_cases h' : v.val ≤ i.val <;> omega)⟩
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h' : v.val ≤ i.val <;> omega
  have res : UserResources w (traceWith e sig b l') := by
    refine src.resources.transfer rtD io rootF dma ?_ ?_
    · intro v live'
      by_cases vc : v = c
      · subst vc
        refine .inr ?_
        change (cwd (traceWith e sig b l').cpu.external v).toNat < 256
        rw [vm.work]
        exact fres.small
      · refine .inl ⟨prior' v vc live',?_⟩
        apply frU.load (n := 32)
        have fv := field_nat v (off := 724) (by decide)
        have := v.isLt
        exact ⟨by omega,by omega,fun q lo' hi'' => recKeep v vc q ⟨by omega,by omega⟩⟩
    · intro v live'
      by_cases vc : v = c
      · subst vc
        exact ⟨by rw [vm.start]; exact brkF.lo,by rw [vm.start,vm.cur]; exact brkF.order,
          by rw [vm.cur]; exact brkF.hi⟩
      · exact (src.resources.brk v (prior' v vc live')).frame (frU.mono fun q hq => by
          unfold UserAlloc.brkArea Window at hq
          exact recKeep v vc q ⟨by omega,by omega⟩)
  have savedM : ∀ t, t < 22 → WordAt mem (cell (procTF i) t)
      (trapWord (view (traceWith e sig b (k+1))).regs t) := by
    intro u hu
    apply (savedF u hu).frame toM
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) u).toNat = (procTF i).toNat + 8*u := addr_sum _ _ (by omega)
    have at2 : (cell (procTF i) u + BitVec.ofNat 64 q).toNat =
        (cell (procTF i) u).toNat + q := addr_sum _ _ (by omega)
    refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),
      SysTransition.succ_off_records (by omega) (by omega) (by by_cases h' : i.val ≤ c.val <;> omega)
        (by omega) (SysTransition.refs_below (by omega)) (by omega)⟩
  have words := (SysTransition.answer_write savedM ((memLoad f.cpu.external 0x20d1f4 32).setWidth 64)).transfer
    fromM
  have fsLowF : (memLoad f.cpu.external (fieldAddr i 736) 64).toNat < 2^47 := by
    rw [SysTransition.ForkNM.controlWord userF i 736 (.inr rfl)]
    exact src.peers.active.fsLow
  have fx : FxState.ValidSlot (traceWith e sig b l').cpu.external i :=
    copy.valid.frame (successParentFx live ok diff)
  have peers := SysTransition.successPeers src.peers frU diff fx
    (fun _ => childPeer child vm fsLowF savedF)
  have cur : memLoad (traceWith e sig b l').cpu.external 0x20d1f0 32 =
      memLoad (traceWith e sig b k).cpu.external 0x20d1f0 32 :=
    frU.load (n := 32) ⟨by decide,by decide,fun q lo' hi'' => by
      simp only [BitVec.reduceToNat] at lo' hi''
      exact lowKeep q (by omega) (by omega)⟩
  have lle : k' ≤ l := Nat.le_trans (spanLe scanned) (spanLe pspan)
  have ticks : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l'
      (traceWith e sig b l') :=
    (pre.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
      ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans (body.map fun _ _ _ _ _ g => g.1)
  refine ⟨⟨⟨k+1,_,1,p,by decide,ticks,by omega⟩,⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩,atS,
    ⟨_,words⟩,?_,?_,sel,(dF.trans dd).ordinary fa.ordinary,cond,common,reg,peers,res⟩,
    SysTransition.successPending frU fun h1 => absurd (cState.symm.trans h1) (by decide),
    fun v _ h1 => (SysTransition.SuccNM.state frU fun ec =>
      absurd (cState.symm.trans (ec ▸ h1)) (by decide)).trans h1,frU,words⟩
  · rw [SlotModel.Schedule.current,cur,SlotModel.SysTransition.current_load,ent.origin.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact (SysTransition.SuccNM.state frU diff).trans
      ((field_load (traceWith e sig b k) i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec ent.origin.runnable))

theorem forkSuccessQueue (p : Assembly.Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip)
    (dormant : NetRun.DenialVisit.DormantFds (traceWith e sig b k).cpu.external)
    {f : PlatformState} (hand : CopyHandoffWithTrapWords w e sig b k i ip l f) :
    ∃ c : Fin 16, i ≠ c ∧ c ≠ 0 ∧ i ≠ 0 ∧ ∃ cost, 3 ≤ cost ∧ Resume.PlanCost e sig
      (SuccessTameTick w e sig b i c (NetRun.pidCounter f)) cost l f (fun l' d =>
      RunGuardCold.AnswerReady w e sig b (UserResources w) i
        ((memLoad f.cpu.external 0x20d1f4 32).setWidth 64) l' d ∧
      PendingKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
      (∀ v, v ≠ i → SlotModel.Schedule.stateWord (traceWith e sig b k).cpu.external v = 1 →
        SlotModel.Schedule.stateWord d.cpu.external v = 1) ∧
      (∃ rs, ForkLive w rs i c (view f) (view d)) ∧
      Frame (SuccNM i c) (traceWith e sig b k).cpu.external d.cpu.external) := by
  obtain ⟨k',a,h,x,l0,d0,pre,ent,hspan,fa,sspan,pspan,userF,c,diff,big,free,selF,kF,dF,mxF,dmaF,
    memF,copy,fres,ok,savedF⟩ := hand
  have pn : i ≠ 0 := CopyHandoff.caller_ne_zero ⟨k',a,h,x,l0,d0,pre,ent,hspan,fa,sspan,pspan,userF,
    c,diff,big,free,selF,kF,dF,mxF,dmaF,memF,copy,fres,ok⟩
  have dz : c ≠ 0 := fun eq => by rw [eq] at big; exact absurd big (by decide)
  obtain ⟨n2,big2,plan⟩ := successTameStages (k := l) (model := b) (sig := sig) call.env selF dmaF copy
    fa.entry.bx fa.entry.r15 fres.ret fres.run dz memF ok
  refine ⟨c,diff,dz,pn,n2,big2,plan.weaken ?_⟩
  rintro l' d ⟨cspan,lo,_,sel,dma,_,dd,_,live,_,stages⟩
  obtain ⟨ready,pend,state,fr,_⟩ := forkSuccessReady p src log call dormant
    ⟨k',a,l0,d0,pre,ent,hspan,sspan,pspan⟩ fa userF pn free selF dF mxF copy fres ok savedF
    cspan (by omega) sel dma dd live stages
  exact ⟨ready,pend,state,⟨_,live⟩,fr⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
