import Kernel.Proofs.IngressRunDuet
import Kernel.Proofs.IngressRunTimedCursor
import Kernel.Proofs.RunNmiSlotIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open IngressFilter
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z l r : PlatformState} {i rank : Nat} {c d : RxCompletion}
  {cs ds : List RxCompletion} {f g : ByteArray} {whole : Bool}
  {I : Invariant} {J : Strengthening} {pc : Addr} {ps : List Addr} {t u : BusCpu}

theorem ReadPair.timed (h : ReadPair w x y rank c d f g whole) (mt : Matches (view x) (view y))
    (ins : Installed x.cpu.external (effectiveCfg pin w.deviceMac)) (present : Present x.cpu.external)
    (ip : (view x).pc = 0x207560) (data : x.cpu.GPR[6] = ptr c.id c.metadata.offset.toNat)
    (config : x.cpu.GPR[7] = cfgPtr) (len : x.cpu.GPR[2].toNat = f.size)
    (stack : Inside Inputs (view x).sp 8) (ret : memLoad x.cpu.external (view x).sp 64 = 0x2097bd) :
    Timed.Leaf (RxPost.Buffer c.id) (callPCs f.size) (view x)
        (Exit (effectiveCfg pin w.deviceMac) f (view x)) ∧
    Timed.Leaf (RxPost.Buffer c.id) (callPCs f.size) (view y)
        (Exit (effectiveCfg pin w.deviceMac) g (view y)) := by
  refine ⟨Timed.fullCall h.bytes h.idBound h.fits ins present ip data config len stack ret,?_⟩
  have sp : (view y).sp = (view x).sp := by rw [View.sp,View.sp,View.reg,View.reg,mt.regs]
  rw [h.size]
  refine Timed.fullCall h.other h.idBound (by rw [← h.size]; exact h.fits) (ins.frame mt.mem)
    (fun q hq => by rw [mt.mem q hq]; exact present q hq) (mt.pc.trans ip) ?_ ?_ ?_
    (sp.symm ▸ stack) ?_
  · rw [mt.regs]; exact data
  · rw [mt.regs]; exact config
  · rw [mt.regs,← h.size]; exact len
  · rw [sp,mt.mem.load (n := 64) stack]; exact ret

inductive Comparing (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) : List Addr → Relation where
  | run {a z x y : PlatformState} {i rank : Nat} {c d : RxCompletion}
      {cs ds : List RxCompletion} {f g : ByteArray} {whole : Bool} {ps : List Addr} :
      ReadPair w a z rank c d f g whole → CpuEq a z →
      a.cpu.GPR[15] = (if whole then 1 else 0) →
      Timed.Cursor (effectiveCfg pin w.deviceMac) f w e sig b a rank c cs ps i x →
      Timed.Cursor (effectiveCfg pin w.deviceMac) g w (withRx e rx) sig b z rank d ds ps i y →
      Aligned x y → Comparing w e rx sig b ps i x y
  | interrupted {x y l r : PlatformState} {i : Nat} {o s : StepObs} {pc : Addr} {ps : List Addr} :
      PrivateBacked x.cpu.external →
      SlotModel.KernelInterruption w e sig i x l o →
      SlotModel.KernelInterruption w (withRx e rx) sig i y r s →
      Comparing w e rx sig b (pc :: ps) (i+1) l r →
      Comparing w e rx sig b (pc :: ps) i x y

theorem Comparing.start (pair : Pair J w e rx sig b i x y) (same : CpuEq x y)
    (read : ReadPair w x y rank c d f g whole)
    (flag : x.cpu.GPR[15] = if whole then 1 else 0)
    (left : SlotModel.HighCert.Ready w e x) (right : SlotModel.HighCert.Ready w (withRx e rx) y)
    (lx : SlotModel.KernelState x) (ry : SlotModel.KernelState y)
    (live : RunService.Reading e sig b rank c cs i x)
    (other : RunService.Reading (withRx e rx) sig b rank d ds i y)
    (ins : Installed x.cpu.external (effectiveCfg pin w.deviceMac))
    (ip : x.cpu.RIP = 0x207560) (data : x.cpu.GPR[6] = RunService.source c)
    (config : x.cpu.GPR[7] = cfgPtr) (len : x.cpu.GPR[2].toNat = f.size)
    (stack : Inside Inputs (view x).sp 8) (ret : memLoad x.cpu.external (view x).sp 64 = 0x2097bd) :
    Comparing w e rx sig b (callPCs f.size) i x y := by
  obtain ⟨one,two⟩ := read.timed (pair.matchInput same) ins left.present ip data config len stack ret
  rw [read.id] at two
  exact .run read same flag (.beginCall left lx live one) (.beginCall right ry other two) same.aligned

theorem ReadPair.held (read : ReadPair w a z rank c d f g whole)
    (left : RunService.Reading e sig b rank c cs i x)
    (right : RunService.Reading (withRx e rx) sig b rank d ds i y)
    (lf : Frame (RunService.Held c) a.cpu.external x.cpu.external)
    (rf : Frame (RunService.Held d) z.cpu.external y.cpu.external) :
    ReadPair w x y rank c d f g whole := by
  obtain ⟨_,lhs⟩ := left
  obtain ⟨_,rhs⟩ := right
  have ld := lhs.ring.current.1
  have rd := rhs.ring.current.1
  have other : Frame (RxPost.Buffer c.id) z.cpu.external y.cpu.external := by
    rw [read.id]
    exact rf.mono fun _ hp => .inr hp
  exact ⟨ld,rd,read.id,read.offset,read.idBound,read.len,read.lenRight,read.size,read.nonempty,
    read.fits,read.bytes.frame read.idBound read.fits (lf.mono fun _ hp => .inr hp),
    read.other.frame read.idBound (by rw [← read.size]; exact read.fits) other,
    read.completeLeft.trans (read.left.whole.trans ld.whole.symm),
    read.completeRight.trans (read.right.whole.trans rd.whole.symm),
    read.visits,read.verdict,read.copy⟩

structure AtMask (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x y : PlatformState) : Prop where
  left : SlotModel.HighCert.Ready w e x
  right : SlotModel.HighCert.Ready w (withRx e rx) y
  lx : SlotModel.KernelState x
  ry : SlotModel.KernelState y
  aligned : Aligned x y
  ip : x.cpu.RIP = 0x2097bd
  other : y.cpu.RIP = 0x2097bd
  keep : KeepsRegs [0] x.cpu.GPR y.cpu.GPR
  mask : maskAt (view x) = maskAt (view y)
  pass : maskAt (view x) ≠ 0 → x.cpu.GPR[0] = y.cpu.GPR[0]
  reading : ∃ rank c d cs ds f g whole,
    RunService.Reading e sig b rank c cs i x ∧ RunService.Reading (withRx e rx) sig b rank d ds i y ∧
    ReadPair w x y rank c d f g whole ∧ (maskAt (view x) ≠ 0 → f = g ∧ accept w f = true)

theorem Comparing.finish (h : Comparing w e rx sig b [] i x y) : AtMask w e rx sig b i x y := by
  cases h with
  | run read same flag left right aligned =>
    have lx := left.erase.finish.result
    have ry := right.erase.finish.result
    obtain ⟨eq,mask,pass⟩ := read.exits lx ry (congrArg (·.GPR) same).symm flag
    refine ⟨left.ready,right.ready,left.state,right.state,aligned,lx.pc,ry.pc,eq,mask,?_,
      _,_,_,_,_,_,_,_,left.inv,right.inv,read.held left.inv right.inv left.held right.held,pass⟩
    intro nz
    change (view x).regs[0] = (view y).regs[0]
    rw [lx.result,ry.result,(pass nz).1]

theorem Comparing.advance (h : Comparing w e rx sig b (pc :: ps) i x y)
    (ctx : Context I (Stage J) w e rx sig b i x y)
    (left : BusStep e (raiseSignal (sig i) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig i) y) u)
    (keep : ∀ l r, Comparing w e rx sig b (pc :: ps) (i+1) l r → J w e rx sig b (i+1) l r)
    (next : ∀ l r, Comparing w e rx sig b ps (i+1) l r → J w e rx sig b (i+1) l r) :
    Effects (Stage J) w e rx sig b i x y t u := by
  cases h with
  | interrupted pre p q back =>
    exact RunNmi.interruptEffects ctx pre p q left right (.inr (keep _ _ back))
  | run read same flag lx ry aligned =>
    have pend := aligned.pending
    have pre := PrivateBacked.high lx.ready
    by_cases go : Resume.Pending (raiseSignal (sig i) x)
    · have he := ctx.left.initial.2.1
      have hr := lx.ready.raise (sig i)
      obtain ⟨mid,l,o,s,p⟩ := SlotModel.kernelHandler (sig := sig) (k := i) he
        lx.ready.toReady lx.state.segments lx.erase.current.2 ⟨go,hr.free,hr.run.movss⟩
      obtain ⟨aux,r,v,z,q,_⟩ := RunNmi.filterOther p he ry.ready.toReady ry.state.segments
        ry.erase.current.2 pend.mp
      have back : Comparing w e rx sig b (pc :: ps) (i+2) l r :=
        .run read same flag (lx.resume p).2.2 (ry.resume q).2.2 (aligned.resume p q)
      have cut : Comparing w e rx sig b (pc :: ps) (i+1) mid aux :=
        .interrupted (RunNmi.slotInterruptBacked (.enter p) pre) (.leave p) (.leave q) back
      exact RunNmi.interruptEffects ctx pre (.enter p) (.enter q) left right (.inr (keep _ _ cut))
    · have clear : ¬ Resume.Pending (raiseSignal (sig i) y) := by
        rw [Resume.pending_raised,← pend,← Resume.pending_raised]
        exact go
      obtain ⟨l,_,lc,lp,ln,t',tl,fl⟩ := lx.advance go
      obtain ⟨r,_,rc,rp,rn,u',ur,fr⟩ := ry.advance clear
      have one := RunSecurity.bus_unique tl left
      have two := RunSecurity.bus_unique ur right
      subst t' u'
      have newPair : Comparing w e rx sig b ps (i+1) l r :=
        .run read same flag lp rp (ln.aligned rn (aligned.raise (sig i)))
      obtain ⟨eqL,_⟩ := PlatformStepResult.next.inj (left.retire.symm.trans lc.kernel.edge)
      obtain ⟨eqR,_⟩ := PlatformStepResult.next.inj (right.retire.symm.trans rc.kernel.edge)
      apply ctx.filterEffects pre left right fl fr
      exact .inr (eqL.symm ▸ eqR.symm ▸ next l r newPair)

end Kernel.Proofs.Direct.RunIngress
