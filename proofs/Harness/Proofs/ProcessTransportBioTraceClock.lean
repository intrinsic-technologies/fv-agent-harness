import Harness.Proofs.ProcessTransportBioTraceChecks
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.HighMainBootProtectReturn
import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.ProcessTransportBioGate

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill

open Secure

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n : Nat} {vs : List Word} {ra : Word}

theorem protectCheckTime (p : Launch.Machine.Frame s 0x1642 n vs) (m : GlobalAccess s) :
    ∃ t, StablePath 0 s t (if timely s then 0x1661 else 0x1680) ∧
      gpr t = setReg (setReg (gpr s) 1 (gpr s 0)) 0 0xffff9800 := by
  obtain ⟨x,px,gx⟩ := (StablePath.start (top := 0) (atFrame p)).edit (op := op1642 p.wide) 0x1645 1 (gpr s 0)
    (pinned1642 p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.edit (op := op1645 p.wide) 0x164a 0 0xffff9800
    (pinned1645 p.wide) px.ip rfl rfl
  have regs := gy.trans (congrArg (fun g => setReg g 0 0xffff9800) gx)
  have count : gpr y 1 = gpr s 0 := by rw [regs]; rfl
  obtain ⟨a,pa,ga,ea⟩ := py.plain (op := op164a p.wide) 0x164d
    (pinned164a p.wide) py.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op164d p.wide) 0x1680 0x164f 4
    (pinned164d p.wide) pa.ip rfl rfl
  have fa : cond a 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr y 1 &&& gpr y 1) == 0) := ea.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,count]
  rw [fa] at pb
  have unfoldTime : timely s = ((!(gpr s 0 == 0)) &&
      decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) &&
      decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) := rfl
  rw [unfoldTime]
  cases zero : (gpr s 0 == 0) with
  | true => rw [zero] at pb; exact ⟨b,pb,gb.trans (ga.trans regs)⟩
  | false =>
    rw [zero] at pb
    obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op164f p.wide) 0x1656
      (pinned164f p.wide) ⟨pb.ip,(m.read (x := deadlineAddr) (n := 8) (by decide)).of_external_eq pb.mem⟩ rfl rfl
    obtain ⟨d,pd,gd⟩ := pc.branch (op := op1656 p.wide) 0x1680 0x1658 3
      (pinned1656 p.wide) pc.ip rfl rfl
    have fc : cond c 3 = !decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) := by
      have f : CoreTransfer.status c = cmpSpec (gpr b 1) (memLoad b.external deadlineAddr 64) :=
        sameFlags ec.flags
      rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pb.mem,gb,ga,count]
    rw [fc] at pd
    have same := gd.trans (gc.trans (gb.trans ga))
    cases first : decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) with
    | false => rw [first] at pd; exact ⟨d,pd,same.trans regs⟩
    | true =>
      rw [first] at pd
      obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op1658 p.wide) 0x165f
        (pinned1658 p.wide) ⟨pd.ip,(m.read (x := finishByAddr) (n := 8) (by decide)).of_external_eq pd.mem⟩ rfl rfl
      obtain ⟨t,pt,gt⟩ := pe.branch (op := op165f p.wide) 0x1680 0x1661 3
        (pinned165f p.wide) pe.ip rfl rfl
      have fe : cond e 3 = !decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
        have f : CoreTransfer.status e = cmpSpec (gpr d 1) (memLoad d.external finishByAddr 64) :=
          sameFlags ee.flags
        rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pd.mem,same,count]
      rw [fe] at pt
      cases second : decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) <;>
        rw [second] at pt <;> exact ⟨t,pt,gt.trans (ge.trans (same.trans regs))⟩
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n i j : Nat} {vs : List Word} {ra v : Word}
variable [Separate σ] [StackModel σ]

theorem protectEnter (p : Launch.Machine.Frame s 0x1630 (n+3) [ra])
    (push : StablePush) (room : Launch.Machine.srcEnd + 24 ≤ (stackPtr s).toNat) :
    ∃ t, SavedArgs s t 0x163d n ra ∧ SenderWalk (stackPtr s).toNat s t ∧
      Binary.Change s t ((stackPtr s).toNat - 24) (stackPtr s).toNat := by
  obtain ⟨a,sa⟩ := ((atFrame p).site (pinned1630 p.wide)).pushReg p.bank.room
    0x1631 5 1 (op1630 p.wide).step (op1630 p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,ca⟩ := pushed p sa
  obtain ⟨b,hb,gb⟩ := (StablePath.start (top := 0) (atFrame pa)).edit (op := op1631 p.wide) 0x1634 5 (gpr a 4)
    (pinned1631 p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := afterFrame pa (callbackPath hb) sp
  obtain ⟨c,sc⟩ := ((atFrame pb).site (pinned1634 p.wide)).pushReg pb.bank.room
    0x1636 14 2 (op1634 p.wide).step (op1634 p.wide).writes rfl rfl rfl
  obtain ⟨pc,dc,cc⟩ := pushed pb sc
  obtain ⟨d,sd⟩ := ((atFrame pc).site (pinned1636 p.wide)).pushReg pc.bank.room
    0x1637 3 1 (op1636 p.wide).step (op1636 p.wide).writes rfl rfl rfl
  obtain ⟨pd,dd,cd⟩ := pushed pc sd
  obtain ⟨e,he,ge⟩ := (StablePath.start (top := 0) (atFrame pd)).edit (op := op1637 p.wide) 0x163a 3 (gpr d 2)
    (pinned1637 p.wide) pd.rip rfl rfl
  obtain ⟨t,ht,gt⟩ := he.edit (op := op163a p.wide) 0x163d 14 (gpr e 6)
    (pinned163a p.wide) he.ip rfl rfl
  have top : stackPtr t = stackPtr d := by change gpr t 4 = _; rw [gt,ge]; rfl
  have pt := afterFrame pd (callbackPath ht) top
  have preservedReg : ∀ r : Reg, r ≠ 4 → r ≠ 5 → gpr d r = gpr s r := by
    intro r h4 h5
    have ok : r ∉ ([4] : List Reg) := by simpa using h4
    rw [sd.keep r ok,sc.keep r ok,gb,setReg,ite_eq_right h5,sa.keep r ok]
  have bx : gpr c 3 = gpr s 3 := by rw [sc.keep 3 (by decide),gb]; exact sa.keep 3 (by decide)
  have r14 : gpr b 14 = gpr s 14 := by rw [gb]; exact sa.keep 14 (by decide)
  rw [bx,r14] at pt
  rw [sp] at dc cc
  have xa := CertStep.ofStep (atFrame p) (op1630 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned1630 p.wide) (by decide) (by rw [sa.rip]; decide) sa.step
  have xc := CertStep.ofStep (atFrame pb) (op1634 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned1634 p.wide) (by decide) (by rw [sc.rip]; decide) sc.step
  have xd := CertStep.ofStep (atFrame pc) (op1636 p.wide) ⟨pc.rip,pc.bank.room⟩
    (pinned1636 p.wide) (by decide) (by rw [sd.rip]; decide) sd.step
  obtain ⟨start,startBytes⟩ := push xa sa (by omega) (by decide)
  obtain ⟨middle,middleBytes⟩ := push xc sc (by rw [sp]; omega) (by decide)
  obtain ⟨endAt,endAtBytes⟩ := push xd sd (by omega) (by decide)
  refine ⟨t,⟨pt,?_,by rw [top]; omega,?_,?_,?_⟩,
    ⟨start.join (hb.safe.join (middle.join (endAt.join ht.safe))),
      (startBytes.join (hb.stable.mono (Nat.zero_le _))).join
        ((middleBytes.mono (by rw [sp]; omega)).join
          ((endAtBytes.mono (by omega)).join (ht.stable.mono (Nat.zero_le _))))⟩,?_⟩
  · rw [top,sd.sp,pushAddr,BitVec.sub_add_cancel,sc.sp,pushAddr,BitVec.sub_add_cancel,
      sp,sa.sp,pushAddr,BitVec.sub_add_cancel]
  · rw [gt,ge]; exact preservedReg 2 (by decide) (by decide)
  · rw [gt,ge]; exact preservedReg 6 (by decide) (by decide)
  · intro r h
    have disj : ∀ r ∈ ([12,13,15] : List Reg), r ≠ 14 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 := by decide
    obtain ⟨h14,h3,h4,h5⟩ := disj r h
    rw [gt,ge,setReg,ite_eq_right h14,setReg,ite_eq_right h3,preservedReg r h4 h5]
  · exact ((ca.expand (by omega) (Nat.le_refl _)).then (.still hb.mem)).then
      ((cc.expand (by omega) (by omega)).then ((cd.expand (by omega) (by omega)).then (.still ht.mem)))
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n i j : Nat} {vs : List Word} {ra v : Word}
variable [Separate σ] [StackModel σ]

structure TraceAsking (root a b x : X86.State σ) (n : Nat) (ra : Word) : Prop where
  args : SavedArgs root a 0x163d (n+6) ra
  prologue : CertWalk root a
  change : Binary.Change root a ((stackPtr root).toNat - 24) (stackPtr root).toNat
  call : CertClockCall a b x 0x1642

theorem protectAsk (p : Launch.Machine.Frame s 0x1630 (n+9) [ra])
    (push : StablePush) (room : Launch.Machine.srcEnd + 72 ≤ (stackPtr s).toNat) :
    ∃ a b x, TraceAsking s a b x n ra ∧ SenderWalk (stackPtr s).toNat s x := by
  obtain ⟨a,ha,wa,ca⟩ := protectEnter (n := n+6) p push (by omega)
  have pa := ha.point
  obtain ⟨b,call⟩ := (atFrame pa).call pa.bank.room 0x164 0x1642 0xffffeb22
    (pinned163d p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep (atFrame pa) (op163d p.wide) ⟨pa.rip,pa.bank.room⟩
    (pinned163d p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have dist := ha.dist
  obtain ⟨x,h,path,stable⟩ := HighMain.BootTime.callTyped (zone := SiteScope.noFill) pa call cert (by omega)
  exact ⟨a,b,x,⟨ha,wa.path.walk,ca,h⟩,wa.join ⟨path,stable.mono (by omega)⟩⟩

variable {a b x y : X86.State σ} {reading : Clock.Reading}

theorem TraceAsking.protectTest (p : Launch.Machine.Frame s 0x1630 (n+9) [ra]) (request : TraceAsking s a b x n ra)
    (m : GlobalAccess s) (edge : env.syscall x y) (resp : Clock.Response x y reading) :
    ∃ t, Tested env s t (n+6) ra reading ∧ SenderWalk (stackPtr s).toNat y t := by
  have ha := request.args
  have ca := request.change
  have wa := request.prologue
  have req := request.call.request
  obtain ⟨c,hc,back,stable⟩ := HighMain.BootTime.backTyped (zone := SiteScope.noFill) request.call ha.point edge resp (by decide)
  have cc := hc.delta
  have answer := hc.answer
  have pc := hc.frame
  obtain ⟨t,pt,gt⟩ := protectCheckTime pc ((m.keep ca).keep cc)
  have dist := ha.dist
  have ch : Binary.Change s c ((stackPtr s).toNat - 72) (stackPtr s).toNat :=
    (ca.expand (by omega) (Nat.le_refl _)).then (cc.expand (by omega) (by omega))
  have above : floor ≤ (stackPtr s).toNat - 72 := by have := stackBound p; omega
  have under : (stackPtr s).toNat - 72 ≤ 2^64 := by have := (stackPtr s).isLt; omega
  rw [timely,answer,loadBelow (x := deadlineAddr) (n := 64) ch (Nat.le_trans (by decide) above) under,
    loadBelow (x := finishByAddr) (n := 64) ch (Nat.le_trans (by decide) above) under] at pt
  have top : stackPtr t = stackPtr c := by change gpr t 4 = _; rw [gt]; rfl
  refine ⟨t,⟨⟨afterFrame pc (callbackPath pt) top,
    by rw [top,hc.sp,ha.sp],by rw [top,hc.sp]; exact dist,?_,?_,?_⟩,
    ch.then (.still pt.mem),by rw [gt]; rfl,⟨x,y,(hc.path.prepend wa.forget).append pt.walk.forget,resp,
      req.pos,req.syscall,req.clockId⟩⟩,⟨back.join pt.safe,(stable.mono (by omega)).join (pt.stable.mono (Nat.zero_le _))⟩⟩
  · rw [gt]; exact (hc.saved 3 (by decide)).trans ha.length
  · rw [gt]; exact (hc.saved 14 (by decide)).trans ha.pointer
  · intro r hr
    have disj : ∀ r ∈ ([12,13,15] : List Reg), r ≠ 0 ∧ r ≠ 1 ∧ r ∈ preserved := by decide
    obtain ⟨h0,h1,ok⟩ := disj r hr
    rw [gt,setReg,ite_eq_right h0,setReg,ite_eq_right h1,hc.saved r ok,ha.kept r hr]
end

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
