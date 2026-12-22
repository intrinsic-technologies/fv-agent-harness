import Kernel.Proofs.FamilyWait4FreshBody
import Kernel.Proofs.RunGuardFreshBlocked
import Kernel.Proofs.ProcessDescriptorsPid

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState PeerFrame PeerImage UserResources)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry AnswerWords slotNum Kept0)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 : Nat} {i : Fin 16} {ip : Addr} {x y : View} {m : Ram}

def Far (i : Fin 16) (m : Ram) (q : Addr) : Prop :=
  Inputs q ∧ SlotModel.SysTransition.OutsideCall i q ∧ Kept0 0x123ff18 m q

theorem far_rec (v : Fin 16) {q : Addr}
    (lo : 0x20d210 + 912 * v.val ≤ q.toNat) (hi : q.toNat < 0x20d210 + 912 * v.val + 912)
    (notTF : v ≠ i ∨ ¬ (0x20d410 + 912 * v.val ≤ q.toNat ∧ q.toNat < 0x20d4c0 + 912 * v.val))
    (notRole : ¬ (0x20d4c0 + 912 * v.val ≤ q.toNat ∧ q.toNat < 0x20d4c0 + 912 * v.val + 12) ∨
      SlotModel.Schedule.stateWord m v ≠ 3) :
    Far i m q := by
  have fn := ProcessRun.field_nat v (off := 0) (by decide)
  have rd := ProcessRun.field_workspace v (off := 0) (n := 912) (by decide)
  have := v.isLt
  have := i.isLt
  have tf := procTF_nat i
  refine ⟨.inl (rd.2.2 q (by rw [fn]; omega) (by rw [fn]; omega)),?_,?_⟩
  · unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
    rw [tf]
    by_cases ev : v = i
    · subst ev
      rcases notTF with ne | out
      · exact absurd rfl ne
      · omega
    · have : v.val ≠ i.val := fun eq => ev (Fin.ext eq)
      by_cases lt : i.val < v.val <;> omega
  · refine ⟨.inl (by omega),by omega,?_,fun t zt hw => ?_⟩
    · unfold Direct.FamilyWait4.Below
      simp only [BitVec.reduceToNat]
      omega
    · unfold Direct.FamilyWait4.FreeWin at hw
      rw [Direct.FamilyWait4.slot_toNat t.isLt] at hw
      by_cases et : t = v
      · subst et
        rcases notRole with nr | nz
        · omega
        · exact nz zt
      · have : t.val ≠ v.val := fun eq => et (Fin.ext eq)
        have := t.isLt
        by_cases lt : t.val < v.val <;> omega

theorem far_low {q : Addr} (inp : Inputs q) (out : SlotModel.SysTransition.OutsideCall i q)
    (range : q.toNat < 0x1208000 ∨ (0x1a00000 ≤ q.toNat ∧ q.toNat < 0xa8000000))
    (roles : ∀ t : Fin 16, ¬ (0x20d4c0 + 912 * t.val ≤ q.toNat ∧ q.toNat < 0x20d4c0 + 912 * t.val + 12)) :
    Far i m q :=
  ⟨inp,out,SlotModel.SysTransition.kept0_intro (S := 0x123ff18) (.inl rfl) range roles⟩

theorem far_field (v : Fin 16) {off len : Nat} (h1 : off + len ≤ 912)
    (notTF : v ≠ i ∨ 688 ≤ off ∨ off + len ≤ 512)
    (notRole : 700 ≤ off ∨ off + len ≤ 688 ∨ SlotModel.Schedule.stateWord m v ≠ 3) :
    Inside (Far i m) (ProcessRun.fieldAddr v off) len := by
  have fn := ProcessRun.field_nat v (off := off) (by omega)
  have rd := ProcessRun.field_workspace v (off := off) (n := len) h1
  refine ⟨rd.1,rd.2.1,fun q lo hi => ?_⟩
  rw [fn] at lo hi
  refine far_rec v (by omega) (by omega) ?_ ?_
  · rcases notTF with ne | h2 | h2
    · exact .inl ne
    · exact .inr (by omega)
    · exact .inr (by omega)
  · rcases notRole with h2 | h2 | h2
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr h2

theorem far_cur : Inside (Far i m) 0x20d1f0 4 :=
  ⟨by decide,by decide,fun q lo hi => by
    have g : SlotModel.SysTransition.GuardBytes q := .inl ⟨lo,hi⟩
    simp only [BitVec.reduceToNat] at lo hi
    exact far_low g.input (g.outside i) (.inl (by omega)) fun t => by have := t.isLt; omega⟩

theorem far_owner : Inside (Far i m) 0x20d1f8 4 :=
  ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,fun q lo hi => by
    have inp := (SlotModel.fpuOwner.2.2 q lo hi).input
    simp only [BitVec.reduceToNat] at lo hi
    have := i.isLt
    have tf := procTF_nat i
    refine far_low inp ?_ (.inl (by omega)) fun t => by have := t.isLt; omega
    unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
    rw [tf]
    omega⟩

theorem far_boot {q : Addr} (hp : BootPT.area q) : Far i m q := by
  have rg := hp
  unfold BootPT.area at rg
  refine far_low (Direct.Inputs.tables hp) ?_ (.inr ⟨rg.1,by omega⟩) fun t => by
    have := t.isLt; omega
  unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem far_driver {q : Addr} (hp : RunService.DriverWord q) : Far i m q := by
  have rg := hp.range
  refine far_low hp.input ?_ (.inl (by omega)) fun t => by have := t.isLt; omega
  unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem far_root {q : Addr} (hp : Direct.Window 0x20d010 8 q) : Far i m q := by
  unfold Direct.Window at hp
  have := i.isLt
  refine far_low (FsRun.Records.input ⟨by omega,by omega⟩) ?_ (.inl (by omega)) fun t => by
    have := t.isLt; omega
  unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem far_brk (v : Fin 16) {q : Addr} (hp : UserAlloc.brkArea v q) : Far i m q :=
  ⟨(resource_keep (i := i) (.inr ⟨v,.inr (.inr hp)⟩)).1,
    (resource_keep (i := i) (.inr ⟨v,.inr (.inr hp)⟩)).2.1,
    SlotModel.SysTransition.kept_brk (.inl rfl) v hp⟩

theorem far_held {v : Fin 16} (ne : v ≠ i) (nz : SlotModel.Schedule.stateWord m v ≠ 3) {q : Addr}
    (hp : SlotModel.Schedule.HeldBytes v q) : Far i m q := by
  rcases hp with pt | win
  · exact far_boot pt
  · unfold Window at win
    rw [procTF_nat] at win
    exact far_rec v (by omega) (by omega) (.inl ne) (.inr nz)

theorem far_fx (v : Fin 16) {q : Addr} (hp : FxState.Save.region v q) : Far i m q := by
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  exact far_rec v (by omega) (by omega) (.inr (by omega)) (.inl (by omega))

variable [Kernel.Proofs.NetworkConfig]

theorem waitAnswer (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 24 0x200cae x) (mt : Matches x (view h))
    (body : Span e sig (Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (fun y => ∃ z : View, SlotModel.SysTransition.WaitDone 0x123ff18
        (Direct.HighCert.mask w (view h)) i z ∧ Direct.HighCert.Shadow w z y) c)
    (kc2 : Direct.SysTransition.kernelCode c.cpu.CS)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (Tick w e sig b) 14 l2 c (fun l' d =>
      ∃ r, AnswerReady w e sig b (UserResources w) i r l' d) := by
  have hb := p.boot
  have hw := hb.1
  have o := ent.origin
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have kst := SlotModel.SysTransition.KernelState.ofTrapResult kc res kc2
  obtain ⟨post,_,kept2,data2,_,backing,yv,⟨z,done,shz⟩,rel,stable⟩ := res
  have frHC : Frame (Kept0 0x123ff18 h.cpu.external) h.cpu.external c.cpu.external :=
    SlotModel.SysTransition.waitActual hw stack done shz stable
  have stHC := SlotModel.SysTransition.waitState hw stack done shz rel
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have spY : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have word : memLoad (view h).ram 0x123ff18 64 = 0x200cae := by
    have w0 := hd.word
    rw [spY] at w0
    exact (mt.mem.load (by direct_bounds)).trans w0
  have low (q : Addr) (hq : q.toNat < 2^32) : ¬ w.inPayload 3 q := fun key => by
    rw [payload_iff hw] at key
    omega
  have retw : memLoad (Direct.HighCert.mask w (view h)).ram 0x123ff18 64 = 0x200cae := by
    have g : Inside (fun q => q.toNat < 2^32) 0x123ff18 (64/8) :=
      ⟨by decide,by decide,fun _ _ hi => by simp only [BitVec.reduceToNat] at hi; omega⟩
    have mfr : Frame (fun q => q.toNat < 2^32) (view h).ram (Direct.HighCert.mask w (view h)).ram :=
      fun q hq => ((Direct.HighCert.Shadow.masked w (view h)).mem q (low q hq)).symm
    exact (mfr.load g).trans word
  obtain ⟨rv,mv,rt⟩ := SlotModel.SysTransition.WaitDone.returned done
  have rep : SlotModel.SysTransition.Reply i (view c) := by
    refine ⟨rel.pc.trans (shz.pc.trans (rt.pc.trans retw)),?_,?_,?_⟩
    · rw [rel.regs,shz.regs,rt.sp]
      decide
    · rw [rel.regs,shz.regs,rt.bx]
      show (view h).regs[3] = _
      rw [mt.regs,hd.keep 3 (by decide) (by decide)]
      exact fresh.bx
    · rw [rel.regs,shz.regs,rt.r15]
      show (view h).regs[15] = _
      rw [mt.regs,hd.keep 15 (by decide) (by decide)]
      exact fresh.stride
  have topH : memLoad (view h).ram 0x123ff48 64 = 0x2070b2 := by
    have s1 : memLoad (view h).ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [s1,hd.mem,SlotModel.SysTransition.pushed]
    refine (read_past _ _ _ _ _ ?_).trans fresh.ret.read
    rw [fresh.spAt]; decide
  have top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2 := by
    refine (frHC.load ⟨by decide,by decide,fun q lo hi' => ?_⟩).trans topH
    simp only [BitVec.reduceToNat] at lo hi'
    refine ⟨.inl (by omega),by omega,?_,fun t _ hw => ?_⟩
    · unfold Direct.FamilyWait4.Below
      simp only [BitVec.reduceToNat]
      omega
    · unfold Direct.FamilyWait4.FreeWin at hw
      rw [Direct.FamilyWait4.slot_toNat t.isLt] at hw
      have := t.isLt
      omega
  have stateInside (v : Fin 16) :
      Inside (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
        (ProcessRun.fieldAddr v 688) (32/8) := by
    have fn := ProcessRun.field_nat v (off := 688) (by decide)
    have rd := ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)
    have := v.isLt
    have := i.isLt
    have tf := procTF_nat i
    refine ⟨rd.1,rd.2.1,fun q lo hi => ⟨.inl (rd.2.2 q lo hi),?_⟩⟩
    rw [fn] at lo hi
    unfold SlotModel.SysTransition.OutsideCall OutsideTF Window
    rw [tf]
    by_cases lt : i.val ≤ v.val <;> omega
  have stAH (v : Fin 16) : SlotModel.Schedule.stateWord h.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v := frAH.load (stateInside v)
  have stJA (v : Fin 16) : SlotModel.Schedule.stateWord a.cpu.external v =
      SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external v :=
    ent.frame.load ((stateInside v).mono fun _ hq => hq.1)
  have runJ : SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i = 1 :=
    (ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec o.runnable)
  have runH : SlotModel.Schedule.stateWord h.cpu.external i = 1 :=
    (stAH i).trans ((stJA i).trans runJ)
  have runC : SlotModel.Schedule.stateWord c.cpu.external i = 1 := by
    rcases stHC i with eq | ⟨three,_⟩
    · exact eq.trans runH
    · rw [runH] at three
      exact absurd three (by decide)
  have stateC : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1 := by
    rw [SlotModel.SysTransition.state_field]
    exact runC
  apply (replyPlan (b := b) (l := l2) he rep top stateC value post.toReady kst).weaken
  rintro l' d ⟨reply,lo,rdD,kcD,kpD,dkD,t,atS,tram,mtD⟩
  have stepsD : Span e sig (SlotModel.KernelChecked w e sig) l2 c l' d :=
    reply.map fun _ _ _ _ _ s => s.1.kernel
  have frT : Frame (fun q => Inputs q ∧ OutsideTF (procTF i) q) (view c).ram t.ram := by
    rw [tram]
    have ra := SlotModel.SysTransition.rax_nat i
    have tf := procTF_nat i
    have hi := i.isLt
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo' hi'
    have out := hq.2
    unfold OutsideTF Window at out
    rw [tf] at out
    omega
  have frCD : Frame (fun q => Inputs q ∧ OutsideTF (procTF i) q) c.cpu.external d.cpu.external :=
    frT.trans (mtD.mem.mono fun _ hp => hp.1)
  have master {R : Addr → Prop} (sub : ∀ q, R q → Far i h.cpu.external q) :
      Frame R (traceWith e sig b j).cpu.external d.cpu.external :=
    (ent.frame.mono fun q hq => (sub q hq).1).trans
      ((frAH.mono fun q hq => ⟨(sub q hq).1,(sub q hq).2.1⟩).trans
        ((frHC.mono fun q hq => (sub q hq).2.2).trans
          (frCD.mono fun q hq => ⟨(sub q hq).1,(sub q hq).2.1.1⟩)))
  have masterLoad {addr : Addr} {len : Nat} (g : Inside (Far i h.cpu.external) addr (len/8)) :
      memLoad d.cpu.external addr len = memLoad (traceWith e sig b j).cpu.external addr len :=
    (master (R := Far i h.cpu.external) fun _ hq => hq).load g
  have stDC (v : Fin 16) : SlotModel.Schedule.stateWord d.cpu.external v =
      SlotModel.Schedule.stateWord c.cpu.external v :=
    frCD.load ((stateInside v).mono fun _ hq => ⟨hq.1,hq.2.1⟩)
  have stDJ (v : Fin 16) : SlotModel.Schedule.stateWord d.cpu.external v =
        SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external v ∨
      ((24 : Addr) = 24 ∧ SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external v = 3 ∧
        SlotModel.Schedule.stateWord d.cpu.external v = 0) := by
    rcases stHC v with eq | ⟨three,zero⟩
    · exact .inl ((stDC v).trans (eq.trans ((stAH v).trans (stJA v))))
    · exact .inr ⟨rfl,by rw [← stJA v,← stAH v]; exact three,(stDC v).trans zero⟩
  have runD : SlotModel.Schedule.stateWord d.cpu.external i = 1 := (stDC i).trans runC
  have liveJ (v : Fin 16) (now : Transport.live ProcessRun.lm d v) :
      Transport.live ProcessRun.lm (traceWith e sig b j) v :=
    RunGuardCold.parkLive (nr := 24) (stDJ v) now
  have notZombie (v : Fin 16) (now : Transport.live ProcessRun.lm d v) :
      SlotModel.Schedule.stateWord h.cpu.external v ≠ 3 := by
    intro three
    rcases stHC v with eq | ⟨_,zero⟩
    · have dz : SlotModel.Schedule.stateWord d.cpu.external v = 3 := (stDC v).trans (eq.trans three)
      exact SlotModel.SysTransition.live_state now dz
    · have dz : SlotModel.Schedule.stateWord d.cpu.external v = 0 := (stDC v).trans zero
      have e0 : (Transport.procField ProcessRun.lm d v ProcessRun.lm.procStateOff).toBitVec = 0 :=
        (ProcessRun.field_load d v (off := 688) (by decide)).symm.trans dz
      unfold Transport.live at now
      rcases now with h1 | h1 <;> rw [h1] at e0 <;> exact absurd e0 (by decide)
  have kAD : SlotModel.Kept a d := kp.trans (kept2.trans kpD)
  have dAD : SlotModel.DataKept a d := dk.trans (data2.trans dkD)
  have memH : UserRun.UserMemory h.cpu.external :=
    SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  have memC : UserRun.UserMemory c.cpu.external :=
    SlotModel.HighCert.TrapSecure.memory secure kept2 memH
  have bootAD : Frame BootPT.area a.cpu.external d.cpu.external :=
    (frAH.mono fun q hq => ⟨(far_boot (i := i) (m := h.cpu.external) hq).1,
        (far_boot (i := i) (m := h.cpu.external) hq).2.1⟩).trans
      ((frHC.mono fun q hq => (far_boot (i := i) hq).2.2).trans
        (frCD.mono fun q hq => ⟨(far_boot (i := i) (m := h.cpu.external) hq).1,
          (far_boot (i := i) (m := h.cpu.external) hq).2.1.1⟩))
  have sel := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rdD,kcD,sel.system.transfer kAD.regs,rdD.image sel.image bootAD,
      kAD.root.trans sel.root,SlotModel.KernelChecked.memory stepsD post.toReady rdD kpD memC,
      by rw [dAD.debugctl]; exact sel.off⟩
  have pushFrame : Frame FsRun.Records y.ram x.ram := by
    rw [hd.mem,SlotModel.SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo
  have words : ∀ s, s < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) s)
      (SlotModel.SysTransition.trapWord (view a).regs s) := by
    intro s hs
    have tf := procTF_nat i
    have hi := i.isLt
    have win : Frame (fun q => (procTF i).toNat ≤ q.toNat ∧ q.toNat < (procTF i).toNat + 176)
        y.ram c.cpu.external :=
      ((pushFrame.mono fun _ hq => ⟨by rw [tf] at hq; omega,by rw [tf] at hq; omega⟩).trans
        (mt.mem.mono fun _ hq => FsRun.Records.input ⟨by rw [tf] at hq; omega,by rw [tf] at hq; omega⟩)).trans
        (frHC.mono fun q hq => by
          rw [tf] at hq
          refine ⟨.inl (by omega),by omega,?_,fun t _ hw => ?_⟩
          · unfold Direct.FamilyWait4.Below
            simp only [BitVec.reduceToNat]
            omega
          · unfold Direct.FamilyWait4.FreeWin at hw
            rw [Direct.FamilyWait4.slot_toNat t.isLt] at hw
            have := t.isLt
            by_cases lt : t.val < i.val <;> omega)
    apply (fresh.words s hs).frame win
    intro q hq
    have ck : (Schedule.cell (procTF i) s).toNat = (procTF i).toNat + 8*s :=
      addr_sum _ _ (by omega)
    rw [addr_sum _ _ (by omega)]
    omega
  have wordsT : AnswerWords i (view a) (view c).regs[0] t.ram := by
    rw [tram]
    exact SlotModel.SysTransition.answer_write words _
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rt.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun q lo hi _ => rd.present q (FsRun.Records.input ⟨by omega,by omega⟩)
  have tabHC : Frame FsRun.TableBytes h.cpu.external c.cpu.external :=
    frHC.mono fun _ hq => SlotModel.SysTransition.kept_tables (.inl rfl) hq
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    rth.fields tabHC fun q lo hi _ => post.toReady.present q (FsRun.Records.input ⟨by omega,by omega⟩)
  have rtd : FsRun.RuntimeTables w d.cpu.external := by
    have rT : FsRun.RuntimeTables w t.ram := by
      rw [tram]
      exact SlotModel.FsRecovery.SysClose.returned_tables rtc i _
    exact rT.frame (mtD.mem.mono fun _ hp => FsRun.Records.input hp)
  have sameAC : FsRun.SameChannels a.cpu.external c.cpu.external :=
    (FsRun.TableBytes.channels (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)).trans
      (FsRun.TableBytes.channels tabHC)
  have filesCD : Frame Registry.fileBytes c.cpu.external d.cpu.external :=
    reply.fold (fun _ z => Frame Registry.fileBytes c.cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.1.frame.mono kept_files)
  have path : Span e sig (Tick w e sig b) k a l' d :=
    ((hist.map fun _ _ _ _ _ s => .inr (.inl s)).trans body).trans
      (reply.map fun _ _ _ _ _ s => .inr (.inl s))
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path ent.state ent.covered
    (fun hit _ => ⟨(hit.park hw).2.2.1,(hit.park hw).2.2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  have channels := FsRun.Channels.of_span chK ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered path (fun _ _ _ _ hit => (hit.park hw).2.2.2.2.2)
    (sameAC.trans (FsRun.SameChannels.of_files filesCD))
    (fun v live => by
      rcases stDJ v with same | ⟨_,_,zero⟩
      · have eq : SlotModel.Schedule.stateWord d.cpu.external v =
            SlotModel.Schedule.stateWord a.cpu.external v := same.trans (stJA v).symm
        exact RunGuardCold.parkLive (nr := 0) (.inl eq) live
      · have e0 : (Transport.procField ProcessRun.lm d v ProcessRun.lm.procStateOff).toBitVec = 0 :=
          (ProcessRun.field_load d v (off := 688) (by decide)).symm.trans zero
        unfold Transport.live at live
        rcases live with h1 | h1 <;> rw [h1] at e0 <;> exact absurd e0 (by decide))
    roles
  have fixL := ProcessDescriptors.Fixed.of_spanC fixK ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered path (fun _ _ _ _ hit => ⟨(hit.park hw).2.2.2.2.2,(hit.park hw).1.1.kernel⟩)
    (sameAC.trans (FsRun.SameChannels.of_files filesCD))
    (fun v live => by
      rcases stDJ v with same | ⟨_,_,zero⟩
      · have eq : SlotModel.Schedule.stateWord d.cpu.external v =
            SlotModel.Schedule.stateWord a.cpu.external v := same.trans (stJA v).symm
        exact RunGuardCold.parkLive (nr := 0) (.inl eq) live
      · have e0 : (Transport.procField ProcessRun.lm d v ProcessRun.lm.procStateOff).toBitVec = 0 :=
          (ProcessRun.field_load d v (off := 688) (by decide)).symm.trans zero
        unfold Transport.live at live
        rcases live with h1 | h1 <;> rw [h1] at e0 <;> exact absurd e0 (by decide))
    roles
  obtain ⟨dev,regs⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hw).trans
    (path.map fun _ _ _ _ _ s => (s.park hw).2.2.2.2.1)
  have svc := dev.guardedInterval hb call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (call.callerTables src.user)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have descD : UserRun.TableFrame a d :=
    ((UserRun.TableFrame.block steps).trans (SlotModel.HighCert.TrapSecure.tables secure)).trans
      (UserRun.TableFrame.block stepsD)
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external :=
    fun q hq => ((master fun _ hp => far_driver hp) q hq).trans (call.call.frame q hq.input).symm
  have common : Commons w e sig b l' d :=
    ⟨roles,⟨owner,channels⟩,rtd.files,rtd.balanced,rtd.ends,tablesK.trans descD,
      SlotModel.KernelChecked.memory stepsD post.toReady rdD kpD memC,
      svc.finish (driver.mono fun _ hp => .inl hp),fixL⟩
  have mxH : h.cpu.MXCSR = a.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  have mxD : d.cpu.MXCSR = c.cpu.MXCSR :=
    reply.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  have cond : UserRun.Conditions w sig l' d := by
    refine ⟨⟨rdD.present,rdD.precise⟩,⟨?_,?_,?_⟩,
      (SlotModel.HighCert.TrapSecure.priorBlock secure (ent.conditions.prior.block steps)).block stepsD,
      descD.gdt ent.conditions.gdt⟩
    · rw [kcD.ss]; rfl
    · rw [kcD.ss]; rfl
    · rw [mxD]; exact mxB (by rw [mxH]; exact ent.conditions.mxcsr)
  have old := src.peers
  have peerFrame (v : Fin 16) (ne : v ≠ i) (now : Transport.live ProcessRun.lm d v) :
      PeerFrame v (traceWith e sig b j).cpu.external d.cpu.external :=
    ⟨master fun _ hq => far_held ne (notZombie v now) hq,master fun _ hq => far_fx v hq,
      fun off wd => masterLoad (far_field v (by rcases wd with rfl | rfl <;> decide)
        (.inr (.inl (by rcases wd with rfl | rfl <;> decide)))
        (.inl (by rcases wd with rfl | rfl <;> decide)))⟩
  have peers : PeerState i d := by
    refine ⟨(masterLoad far_owner).trans old.owned,
      (masterLoad ((far_field i (off := 716) (len := 4) (by decide) (.inr (.inl (by decide)))
        (.inl (by decide))).mono fun _ hq => hq)).trans ?_,
      ⟨(masterLoad (far_field i (off := 728) (len := 8) (by decide) (.inr (.inl (by decide)))
          (.inl (by decide)))).trans old.active.root,?_,
        old.active.fx.frame (master fun _ hq => far_fx i hq)⟩,?_⟩
    · have mode := old.mode
      have ma : SlotModel.Schedule.modeAddr i = ProcessRun.fieldAddr i 716 := by
        apply BitVec.eq_of_toNat_eq
        rw [SlotModel.Schedule.mode_nat,ProcessRun.field_nat i (by decide)]
        omega
      rw [ma] at mode
      exact mode
    · rw [masterLoad (far_field i (off := 736) (len := 8) (by decide) (.inr (.inl (by decide)))
        (.inl (by decide)))]
      exact old.active.fsLow
    · intro v ne now
      have keep := peerFrame v ne now
      obtain ⟨img,status⟩ := old.peer v ne (liveJ v now)
      exact ⟨img.carry keep,status.frame keep⟩
  obtain ⟨ioD,dmaD⟩ := SlotModel.Schedule.resourceKernel hw
    ((SlotModel.Schedule.resourceKernel hw
      (BootLayout.resourcePidSpan hw (BootLayout.resourceIssued src.resources.io src.resources.dma call).1
        (BootLayout.resourceIssued src.resources.io src.resources.dma call).2 pre).1
      (BootLayout.resourcePidSpan hw (BootLayout.resourceIssued src.resources.io src.resources.dma call).1
        (BootLayout.resourceIssued src.resources.io src.resources.dma call).2 pre).2 steps).1.keep
      (frHC.mono fun _ hq => SlotModel.SysTransition.kept_layout (.inl rfl) hq)
      fun q _ hq => backing q hq)
    (fun q hq => backing q ((SlotModel.Schedule.resourceKernel hw
      (BootLayout.resourcePidSpan hw (BootLayout.resourceIssued src.resources.io src.resources.dma call).1
        (BootLayout.resourceIssued src.resources.io src.resources.dma call).2 pre).1
      (BootLayout.resourcePidSpan hw (BootLayout.resourceIssued src.resources.io src.resources.dma call).1
        (BootLayout.resourceIssued src.resources.io src.resources.dma call).2 pre).2 steps).2 q hq))
    stepsD
  have ures : UserResources w d := by
    refine src.resources.transfer rtd ioD (master fun _ hq => far_root hq) dmaD ?_ ?_
    · intro v now
      exact .inl ⟨liveJ v now,masterLoad (far_field v (off := 724) (len := 4) (by decide)
        (.inr (.inl (by decide))) (.inl (by decide)))⟩
    · intro v now
      exact (src.resources.brk v (liveJ v now)).frame (master fun _ hq => far_brk v hq)
  have leH := SlotModel.FaultDispatch.RolesCut.span_le hist
  have leC := SlotModel.FaultDispatch.RolesCut.span_le body
  have ticks : Span e sig (CheckedTick w e sig b) (j+1) (traceWith e sig b (j+1)) l' d :=
    (pre.map (Q := CheckedTick w e sig b)
      fun _ _ _ _ _ hit => ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans
      (path.map fun _ _ _ _ _ s => (s.park hw).1)
  refine ⟨(view c).regs[0],⟨j+1,_,14,p,by decide,ticks,by omega⟩,
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
    ⟨mtD.pc.trans atS.pc,by rw [mtD.regs,atS.sp],by rw [mtD.regs,atS.tf],
      (mtD.mem.load (by direct_bounds)).trans atS.ret⟩,
    ⟨view a,wordsT.transfer mtD.mem⟩,?_,runD,seld,dAD.ordinary ent.data,cond,common,
    svc.registration,peers,ures⟩
  rw [SlotModel.Schedule.current,masterLoad far_cur,SlotModel.SysTransition.current_load,o.current]
  exact (by decide +kernel : ∀ v : Fin 16,
    v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i

end Kernel.Proofs.Direct.RunGuardCold.Fresh
