import Kernel.Proofs.ProcessClock
import Kernel.Proofs.ProcessClockAccess
import Kernel.Proofs.ProcessClockOutput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessClock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (Pick FreshKeep)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (ClockBase CopyOutcome Event Receipt Timespec
  Destination Target PreservedSlot selector destination clockBytes)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow (PhysTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c z : PlatformState} {j k l t q n cost m p : Nat} {i : Fin 16}
  {r ip : Addr} {x : View} {u v : Ram}

theorem handlerStamp {J : Addr → UInt8 → Prop}
    (sample : NanoTime.Sys.Sample J w e sig b p) :
    (traceWith e sig b p).cpu.CPL = 0 ∧ (traceWith e sig b (p+1)).cpu.RIP = 0x2074f2 := by
  obtain ⟨_,y,step⟩ := sample
  obtain ⟨_,ins,svc⟩ := step.bus
  have next : (view (traceWith e sig b (p+1))).pc = y.pc + 2 :=
    (congrArg (·.RIP) svc.cpu).trans ins.raw.pc
  rw [step.ip] at next
  exact ⟨step.ready.toReady.core.priv,next⟩

theorem callerBase (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) x) (base : ClockBase e sig b m x.ram) :
    ClockBase e sig b m (traceWith e sig b j).cpu.external := by
  refine base.frame fun p hp => ?_
  have hi := i.isLt
  have off : SysTransition.OutsideCall i p := by
    unfold SysTransition.OutsideCall OutsideTF Window
    rw [procTF_nat]
    unfold clockBytes Window at hp
    omega
  exact ((fresh.frame p off).trans (entry.frame p (NanoTime.Sys.intact_clock p hp).1)).symm

structure ClockReceipt (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j m q : Nat) (i : Fin 16) (u : Ram) (r : Addr) : Prop where
  tables : Frame (c6iMetalLayout.slotTables i).contains (traceWith e sig b j).cpu.external u
  bytes : Frame (fun pa => (c6iMetalLayout.slotRange i).contains pa ∧
    ¬ Destination (traceWith e sig b j).cpu.external i (regRsi (traceWith e sig b j).cpu) pa)
    (traceWith e sig b j).cpu.external u
  result : Receipt e sig b j m q i u r
  success : r = 0 → ClockBase e sig b m (traceWith e sig b j).cpu.external ∧
    ∃ p, j+197 ≤ p ∧ p+44 ≤ q ∧ Event e sig b p ∧
      (traceWith e sig b p).cpu.CPL = 0 ∧ (traceWith e sig b (p+1)).cpu.RIP = 0x2074f2 ∧
      Timespec e m p i (regRdi (traceWith e sig b j).cpu) (regRsi (traceWith e sig b j).cpu) u

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockReceipt.frame (ans : ClockReceipt e sig b j m q i u r)
    (tree : UserState.Tree u i) (kept : PreservedSlot i u v) :
    ClockReceipt e sig b j m q i v r := by
  refine ⟨ans.tables.trans kept.tables,ans.bytes.trans (kept.slot.mono fun _ hp => hp.1),
    receiptFrame tree kept ans.result,?_⟩
  intro ok
  obtain ⟨base,s,lo,hi,event,priv,pc,data⟩ := ans.success ok
  exact ⟨base,s,lo,hi,event,priv,pc,kept.bytes tree data⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockReceipt.mappings (ans : ClockReceipt e sig b j m q i u r)
    (tree : UserState.Tree (traceWith e sig b j).cpu.external i) (va : Nat) (wr : Bool) (pa : Addr) :
    userByteAddress (traceWith e sig b j).cpu.external i va wr pa ↔
      userByteAddress u i va wr pa := by
  have walk : walkUserVa u (c6iMetalLayout.slotPml4 i) va =
      walkUserVa (traceWith e sig b j).cpu.external (c6iMetalLayout.slotPml4 i) va :=
    tree.holds.walk_frame ans.tables _ _ _ _
  unfold userByteAddress
  rw [walk]

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockReceipt.bootWord (ans : ClockReceipt e sig b j m q i u r) (ok : r = 0) :
    ramReadU64 (traceWith e sig b j).cpu.external 0x629968 = e.clock.sample m :=
  (PrepMap.load64 _ (a := 0x629968) (by decide)).symm.trans (ans.success ok).1.boot

abbrev writes (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j m : Nat)
    (i : Fin 16) :=
  let s := (traceWith e sig b j).cpu
  Target s.external i e m (regRdi s) (regRsi s)

def Copied (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j m : Nat) (i : Fin 16) (x : View) (l : Nat) (h : PlatformState) :
    Resume.Post := fun t c =>
  ∃ p u duration, l+13 ≤ p ∧ p+30+Direct.NanoTime.Sys.extra (view h) ≤ u ∧ u+duration ≤ t ∧
    NanoTime.Sys.Sample (writes e sig b j m i) w e sig b p ∧ Event e sig b p ∧
    HighCert.KernelResult (fun _ => False) w e h
      (CopyOutcome i 0x123fed8 0x200cae x (e.clock.sample p)) c

theorem targetPlan (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) x)
    (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae x (view h))
    (ok : (selector x).toNat ≤ 1)
    (base : ClockBase e sig b m h.cpu.external)
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e h) (kernel : KernelState h)
    (layout : UserMap.LayoutWords x.ram) (backed : UserRun.SlotBacked x.ram i)
    (index : h.stepNum = l) (time : h.tsc = e.clock.sample l) :
    ∃ n, Resume.PlanCost e sig (PhysTickS (i ≠ 0) (writes e sig b j m i) w e sig)
      n l h (Copied w e sig b j m i x l h) := by
  have hw := entry.selected.ready.world
  have path := entry.prefixOf (SysTransition.History.Step.path hist)
  have slots := ClockRow.slotsAt hw fresh (SysTransition.RequestStep.path path.path)
  have image := entry.selected.image.frame
    (fresh.frame.mono fun _ hp => ClockRow.protected_outsideCall hp)
  have clock : ClockBase e sig b m x.ram :=
    ⟨base.sample,sel.boot.symm.trans base.boot,sel.epoch.symm.trans base.epoch,
      sel.freq.symm.trans base.rate⟩
  have nz : Direct.NanoTime.mhz (view h).ram ≠ 0 := by
    change Direct.NanoTime.mhz h.cpu.external ≠ 0
    rw [base.rate]
    decide
  have safe : HighCert.Protects w (writes e sig b j m i) := Target.protect hw
  have stamp := NanoTime.Sys.ClockRow.stampPhysS (C := i ≠ 0) handler ready kernel safe
    Direct.NanoTime.Sys.dispatchStack (ClockRow.stack_sp fresh) sel slots ok nz layout image
    backed path.state path.covered index time
  refine Exists.elim (RunGuardCold.Cost.bindVariable stamp
    (S := Copied w e sig b j m i x l h) ?_) (fun _ p => ⟨_,p⟩)
  rintro u d ⟨hd,sd,kd,dd,p,lo,hi,sample,event,req⟩
  obtain ⟨n,copy⟩ := NanoTime.Sys.ClockRow.copyPhysS (l := u) (C := i ≠ 0) hw handler hd sd
    safe req (by decide) id (journal entry fresh clock req)
  refine ⟨n,copy.history.weaken ?_⟩
  rintro t c ⟨_,le,hc,sc,kc,dc,y,out,mt,stable⟩
  exact ⟨p,u,n,lo,hi,le,sample,event,hc,sc,kd.trans kc,dd.trans dc,y,out,mt,stable⟩

private theorem widenWitness {pc : Addr} {op : Form} {o : StepObs}
    {J L : Addr → UInt8 → Prop} {D : Addr → Prop} (sub : ∀ a v, J a v → L a v)
    (step : HighCert.Witness D J w e sig t h c o x pc op) :
    HighCert.Witness D L w e sig t h c o x pc op := by
  obtain ⟨_,ins,svc⟩ := step.bus
  have widen {d : Write} (log : HighCert.Journal J d) : HighCert.Journal L d :=
    fun p v hit off => sub p v (log p v hit off)
  refine ⟨step.ready,step.segments,step.clear,?_,step.ip,step.same,step.guard,_,
    ⟨ins.uniform,ins.allowed,widen ins.recorded,ins.raw⟩,svc⟩
  cases step.site with
  | direct s => exact .direct s
  | memory s log => exact .memory s fun a => widen (log a)
  | dma s log => exact .dma s fun a => widen (log a)

theorem forClockRow
    (path : Resume.PlanCost e sig (PhysTickS (i ≠ 0) (writes e sig b j m i) w e sig)
      n l h (Copied w e sig b j m i x l h)) :
    Resume.PlanCost e sig (PhysTickS (i ≠ 0) (UserCopy.Bulk.slotStores true i) w e sig)
      n l h (fun t c => Span e sig (PhysTickS (i ≠ 0) (writes e sig b j m i) w e sig) l h t c ∧
        Copied w e sig b j m i x l h t c) := by
  have sub : ∀ p v, writes e sig b j m i p v → UserCopy.Bulk.slotStores true i p v :=
    fun _ _ hit => ⟨rfl,(Target.address hit).slot⟩
  refine (path.history.map ?_).weaken fun y => ⟨y.1,y.2.2⟩
  rintro _ _ _ _ _ ⟨⟨⟨tr,tame,slot⟩,ctrl⟩,rx⟩
  refine ⟨⟨⟨?_,tame,?_⟩,ctrl⟩,rx⟩
  · cases tr with
    | issue step => exact .issue (widenWitness sub step)
    | pause wait => exact .pause wait
  · intro ne
    rcases slot ne with mem | ⟨y,pc,op,step,site⟩ | wait
    · exact .inl mem
    · exact .inr (.inl ⟨y,pc,op,widenWitness sub step,site⟩)
    · exact .inr (.inr wait)

theorem answered (pre : Span e sig (SysTransition.PidStep w e sig) (j+1)
      (traceWith e sig b (j+1)) k a)
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h) (delay : k+183 ≤ l)
    (fresh : SysTransition.Fresh i (view a) x)
    (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae x (view h))
    (ok : (selector x).toNat ≤ 1) (base : ClockBase e sig b m h.cpu.external)
    (body : Span e sig (PhysTickS (i ≠ 0) (writes e sig b j m i) w e sig) l h t c)
    (out : Copied w e sig b j m i x l h t c)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z)
    (replied : t+14 ≤ q) (pk : Pick w e sig b j n i ip (view c).regs[0] cost q z)
    (keep : Frame (FreshKeep i) (traceWith e sig b j).cpu.external z.cpu.external) :
    ClockReceipt e sig b j m q i z.cpu.external (memLoad z.cpu.external (procTF i + 112) 64) := by
  obtain ⟨p,u,duration,lo,hi,le,sample,event,result⟩ := out
  obtain ⟨_,receipt,data⟩ := copyDetails pre entry delay fresh sel ok base lo hi event le
    result reply replied pk
  have bytes := copyFrame pre entry hist body reply pk
  refine ⟨(FreshKeep.tables keep).mono fun _ hp => (UserState.PageReads.slot hp).1,
    fun pa hp => bytes pa ⟨⟨i,hp.1⟩,hp.2⟩,receipt,?_⟩
  intro success
  obtain ⟨early,late,ts⟩ := data success
  obtain ⟨priv,pc⟩ := handlerStamp sample
  exact ⟨callerBase entry fresh ⟨base.sample,sel.boot.symm.trans base.boot,
    sel.epoch.symm.trans base.epoch,sel.freq.symm.trans base.rate⟩,
    p,early,late,event,priv,pc,ts⟩

theorem rejected (m : Nat)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) x)
    (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae x (view h))
    (bad : 1 < (view h).regs[6].toNat)
    (out : HighCert.KernelResult (fun _ => False) w e h
      (Direct.NanoTime.Sys.Invalid 0x200cae (view h)) c)
    (reply : Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z)
    (pk : Pick w e sig b j n i ip (view c).regs[0] cost q z)
    (keep : Frame (FreshKeep i) (traceWith e sig b j).cpu.external z.cpu.external) :
    ClockReceipt e sig b j m q i z.cpu.external (memLoad z.cpu.external (procTF i + 112) 64) := by
  obtain ⟨receipt,slots⟩ := invalidReceipt m pre entry hist fresh sel bad out reply pk
  refine ⟨(FreshKeep.tables keep).mono fun _ hp => (UserState.PageReads.slot hp).1,
    (slots i).mono fun _ hp => hp.1,receipt,?_⟩
  obtain ⟨_,_,_,_,y,invalid,mt,_⟩ := out
  have answer : memLoad z.cpu.external (procTF i + 112) 64 = y.regs[0] :=
    pk.post.answer.answer.words.result.read.trans (congrArg (·[0]) mt.regs)
  rw [answer,invalid.ax]
  intro h
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockReceipt.invalid (ans : ClockReceipt e sig b j m q i u r)
    (bad : r = 0xffffffffffffffea) :
    1 < (regRdi (traceWith e sig b j).cpu).toNat ∧
      Frame (c6iMetalLayout.slotRange i).contains (traceWith e sig b j).cpu.external u := by
  have result := ans.result
  rw [bad] at result
  cases result with
  | invalid id frame => exact ⟨id,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockReceipt.fault (ans : ClockReceipt e sig b j m q i u r)
    (bad : r = 0xfffffffffffffff2) :
    let s := (traceWith e sig b j).cpu
    (regRdi s).toNat ≤ 1 ∧ ¬ NanoTime.Sys.Accepts s.external i (regRsi s) ∧
    Frame (c6iMetalLayout.slotRange i).contains s.external u := by
  have result := ans.result
  rw [bad] at result
  cases result with
  | fault id miss frame => exact ⟨id,miss,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockReceipt.inaccessible (ans : ClockReceipt e sig b j m q i u r)
    (tree : UserState.Tree (traceWith e sig b j).cpu.external i)
    (bad : r = 0xfffffffffffffff2) :
    let s := (traceWith e sig b j).cpu
    ¬ ∀ d < 16, ∃ w pa, userByteAddress s.external i ((regRsi s).toNat+d) w pa ∧
      (true = true → w = true) :=
  faultInaccessible tree (ans.fault bad).2.1

end Kernel.Proofs.Direct.SlotModel.ProcessClock
