import Kernel.Proofs.ProcessSwitchWait
import Kernel.Proofs.FamilyWait4SlotKeep
import Kernel.Proofs.VisitWaitFreshBody
import Kernel.Proofs.ProcessSwitchRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open FamilyWait4 (Stack pushRam)
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (CodeCheck WithRx WaitKcS WaitDone WaitParkTickS
  waitTicksAtPairedS waitParkReturn waitOriginAt procWord maskRet)
open SlotModel.UserCopy.Bulk (slotStores)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open RunGuardCold (ParkHandler ParkReturn)
open RunGuardCold.Fresh

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x : PlatformState} {i v : Fin 16} {k j n first : Nat} {ret S : Addr}
  {u : Option (Fin 16)} {idle flag : Bool}

private abbrev ScanResult (w : InitialWorld) (i : Fin 16) (S : Addr) (a : PlatformState)
    (y : View) : Prop :=
  ∃ z : View, WaitDone S (HighCert.mask w (view a)) i z ∧ HighCert.Shadow w z y

private abbrev ScanTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) : Check :=
  CodeCheck (fun _ => False) (slotStores true i) w e sig
    (WithRx (WaitKcS True (fun _ => False) (slotStores true i) w e sig))

omit [Kernel.Proofs.NetworkConfig] in
private theorem blockReads {z y : View} (hw : valid w) (stack : Stack S)
    (r : FamilyWait4.Returned S (HighCert.mask w (view a)) kBlock
      (pushRam S (HighCert.mask w (view a))) z)
    (done : WaitDone S (HighCert.mask w (view a)) i z)
    (sh : HighCert.Shadow w z y) (stable : Frame (Resume.StableByte w) y.ram c.cpu.external)
    (v : Fin 16) : Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  have kept := SlotModel.SysTransition.waitActual hw stack done sh stable
  rintro p (slot | page | desc)
  · have safe : ¬ w.inPayload 3 p :=
      fun key => (UserRun.fixed_away (i := v) hw (.inr (.inl key))).1 slot
    have body : peek z.ram p = peek (HighCert.mask w (view a)).ram p := by
      rw [r.ram]
      exact FamilyWait4.push_frame stack _ p (FamilyWait4.range_away stack slot)
    exact (stable p (SlotModel.NanoTime.slot_outside hw v p slot).1).trans
      ((sh.mem p safe).trans (body.trans ((HighCert.Shadow.masked w (view a)).mem p safe).symm))
  · exact kept p (SlotModel.SysTransition.kept_boot stack page.1)
  exact kept p (SlotModel.SysTransition.kept_desc stack
    ⟨desc.1,Nat.lt_of_lt_of_le desc.2 (by decide)⟩)

private theorem LiveTarget.plan (target : LiveTarget (view a).ram i v (view a).regs[6])
    (hw : valid w) (he : EnvValid c6iMetalLayout e) (stack : Stack S)
    (ip : (view a).pc = 0x201c50) (sp : (view a).regs[4] = S)
    (caller : Inside Inputs ((view a).regs[7] + 0x2b4) 4)
    (word : memLoad (HighCert.mask w (view a)).ram S 64 = ret)
    (low : ret.toNat < 2^30) (ne : ret ≠ 0x201c50)
    (proc : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i)
    (options : (view a).regs[1] = 0) (ready : SlotModel.HighCert.Ready w e a)
    (seg : SlotModel.Trap.Segments a) (kc : SysTransition.kernelCode a.cpu.CS) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ScanTick w e sig i) m j a (fun _ c =>
      ((True ∧ SlotModel.HighCert.TrapResult (fun _ => False) w e a (ScanResult w i S a) c) ∧
        SysTransition.kernelCode c.cpu.CS) ∧ c.cpu.GPR[0] = kBlock ∧
      ∀ q, Frame (UserState.Reads q) a.cpu.external c.cpu.external) := by
  have safe := slotStores.protects hw true i
  obtain ⟨m,code⟩ := target.code (C := True) (D := fun _ => False) (e := e) (sig := sig)
    hw safe stack ip sp caller (by rw [word]; exact low) proc options
  have pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | pos
    · cases code with
      | done q =>
        obtain ⟨z,r,sh⟩ := q
        exact (ne (word.symm.trans (r.pc.symm.trans (sh.pc.symm.trans ip)))).elim
    exact pos
  have raw := SlotModel.SysTransition.followCodeXK (i := j) code (SlotModel.Trap.handler he)
    ready seg ⟨rfl,rfl,rfl,Frame.refl _⟩ (Frame.refl _) safe HighCert.Policy.none trivial
    WaitKcS.pause kc
  refine ⟨m,pos,raw.weaken ?_⟩
  rintro l c ⟨⟨triv,ready',seg',keep,data,cache,back,y,⟨z,r,sh⟩,mt,stable⟩,kernel⟩
  have done : WaitDone S (HighCert.mask w (view a)) i z := by
    refine .inl ⟨true,?_⟩
    change FamilyWait4.Returned S (HighCert.mask w (view a))
      (FamilyWait4.noneResult true (view a).regs[1]) _ z
    rw [options]
    exact r
  refine ⟨⟨⟨triv,ready',seg',keep,data,cache,back,y,⟨z,done,sh⟩,mt,stable⟩,kernel⟩,?_,
    blockReads hw stack r done sh stable⟩
  change (view c).regs[0] = _
  rw [mt.regs,sh.regs,r.ax]

theorem LiveTarget.fresh (target : LiveTarget (view a).ram i v (view a).regs[6])
    (h : VisitWait.AtHandler w e sig b j i a) (hm : restricted w a.cpu.external)
    (options : (view a).regs[1] = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (VisitWait.BodyTick w e sig b True i) m j a
      (fun l c => VisitWait.BodyPost w e i a l c ∧ c.cpu.GPR[0] = kBlock ∧
        ∀ q, Frame (UserState.Reads q) a.cpu.external c.cpu.external) := by
  obtain ⟨m,pos,raw⟩ := target.plan (sig := sig) (j := j) h.world h.env (.inl rfl)
    h.pc h.sp h.caller h.word (by decide) (by decide) h.proc options h.ready
    (.inl h.kernel.segments) h.kernel.cs
  have tk := waitTicksAtPairedS b raw hm h.world SlotModel.SysTransition.slotStores_dma
    (SlotModel.SysTransition.slotStores_nic h.world)
  exact ⟨m,pos,(tk.map (Q := VisitWait.BodyTick w e sig b True i) fun _ _ _ _ _ hit =>
    ⟨hit.1.dropWait,hit.2,fun _ => WaitKcS.slotEdge hit.1.1.2.1 trivial⟩).weaken
      fun out => out.1.2.2⟩

theorem LiveTarget.park
    (target : LiveTarget (view a).ram (roundSlot first n) v (view a).regs[6])
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24)
    (options : (view a).regs[1] = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (WaitParkTickS w e sig b (roundSlot first n)) m j a
      (fun l c => ParkReturn w e sig b u ret idle flag 24 j a m l c ∧
        c.cpu.GPR[0] = kBlock ∧ ∀ q, Frame (UserState.Reads q) a.cpu.external c.cpu.external) := by
  have hw := h.facts.boot.1
  have ip : (view a).pc = 0x201c50 := by
    have pc := h.atHandler.pc
    rw [show procWord (roundSlot first n) (view x).ram 14 = 24 from nr] at pc
    exact pc
  have caller : Inside Inputs ((view a).regs[7] + 0x2b4) 4 := by
    rw [h.atHandler.proc]
    exact (ProcessRun.field_workspace (roundSlot first n) (off := 692) (n := 4)
      (by decide)).mono fun _ hp => .inl hp
  have kc : SysTransition.kernelCode a.cpu.CS := by
    rcases h.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    exact .inl ctx.cs
  have st := retrySp.choice idle
  have top := maskRet (a := a) (w := w) hw st h.atHandler.ret
  obtain ⟨m,pos,raw⟩ := target.plan (sig := sig) (j := j) hw h.facts.boot.2.1 (.inr st)
    ip h.atHandler.spAt caller top (by decide) (by decide) h.atHandler.proc options
    (SlotModel.HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma)
    h.facts.segments kc
  have tk := waitTicksAtPairedS b raw h.facts.available hw SlotModel.SysTransition.slotStores_dma
    (SlotModel.SysTransition.slotStores_nic hw)
  have plan := SlotModel.Schedule.carry_prior tk.history h.facts.prior
  refine ⟨m,pos,(plan.map fun _ _ _ _ _ hit => ⟨hit.1,hit.2.1.tick,hit.2.2⟩).weaken ?_⟩
  rintro l c ⟨⟨path,le,⟨⟨_,_,⟨⟨⟨_,res⟩,kcc⟩,block,frames⟩⟩,_⟩⟩,prior⟩
  exact ⟨waitParkReturn h (path.map fun _ _ _ _ _ hit => hit.2.1.tick) le res prior
    (SlotModel.SysTransition.ParkRich.mxcsr (path.map fun _ _ _ _ _ hit => hit.2.1))
    (waitOriginAt h res kcc),block,frames⟩

end Kernel.Proofs.Direct.ProcessSwitch
