import Harness.Proofs.ProcessTransportBioTime
import Harness.Proofs.ProcessTransportPollClockCert

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n i j : Nat} {vs : List Word} {ra v : Word}

structure SavedArgs (root s : X86.State σ) (pc n : Nat) (ra : Word) : Prop where
  point : Launch.Machine.Frame s pc n (saved root ra)
  sp : stackPtr s + 8 + 8 + 8 = stackPtr root
  dist : (stackPtr s).toNat + 24 = (stackPtr root).toNat
  length : gpr s 3 = gpr root 2
  pointer : gpr s 14 = gpr root 6
  kept : ∀ r ∈ ([12,13,15] : List Reg), gpr s r = gpr root r

variable [Separate σ]

theorem pushed (p : Launch.Machine.Frame s i (n+1) vs) (e : Pushed s t j v) :
    Launch.Machine.Frame t j n (v::vs) ∧ (stackPtr t).toNat + 8 = (stackPtr s).toNat ∧
      Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat := by
  obtain ⟨q,d,ch⟩ := Clock.pushedFrame p e
  have dist : (stackPtr t).toNat+8 = (stackPtr s).toNat := d.rsp
  exact ⟨q,dist,ch⟩

variable [StackModel σ]

theorem enter (p : Launch.Machine.Frame s 0x1630 (n+3) [ra]) :
    ∃ t, SavedArgs s t 0x163d n ra ∧ CertWalk s t ∧
      Binary.Change s t ((stackPtr s).toNat - 24) (stackPtr s).toNat := by
  obtain ⟨a,sa⟩ := ((atFrame p).site (pinned1630 p.wide)).pushReg p.bank.room
    0x1631 5 1 (op1630 p.wide).step (op1630 p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,ca⟩ := pushed p sa
  obtain ⟨b,hb,gb⟩ := (CertPath.start (atFrame pa)).edit (op := op1631 p.wide) 0x1634 5 (gpr a 4)
    (pinned1631 p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := afterFrame pa hb sp
  obtain ⟨c,sc⟩ := ((atFrame pb).site (pinned1634 p.wide)).pushReg pb.bank.room
    0x1636 14 2 (op1634 p.wide).step (op1634 p.wide).writes rfl rfl rfl
  obtain ⟨pc,dc,cc⟩ := pushed pb sc
  obtain ⟨d,sd⟩ := ((atFrame pc).site (pinned1636 p.wide)).pushReg pc.bank.room
    0x1637 3 1 (op1636 p.wide).step (op1636 p.wide).writes rfl rfl rfl
  obtain ⟨pd,dd,cd⟩ := pushed pc sd
  obtain ⟨e,he,ge⟩ := (CertPath.start (atFrame pd)).edit (op := op1637 p.wide) 0x163a 3 (gpr d 2)
    (pinned1637 p.wide) pd.rip rfl rfl
  obtain ⟨t,ht,gt⟩ := he.edit (op := op163a p.wide) 0x163d 14 (gpr e 6)
    (pinned163a p.wide) he.ip rfl rfl
  have top : stackPtr t = stackPtr d := by change gpr t 4 = _; rw [gt,ge]; rfl
  have pt := afterFrame pd ht top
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
  refine ⟨t,⟨pt,?_,by rw [top]; omega,?_,?_,?_⟩,
    .cons xa (hb.walk.join (.cons xc (.cons xd ht.walk))),?_⟩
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

structure Tested (env : Environment σ) (root t : X86.State σ) (n : Nat) (ra : Word)
    (reading : Clock.Reading) : Prop where
  args : SavedArgs root t (if inTime reading.ns (memLoad root.external deadlineAddr 64)
      (memLoad root.external finishByAddr 64) then 0x1661 else 0x1680) n ra
  delta : Binary.Change root t ((stackPtr root).toNat - 72) (stackPtr root).toNat
  status : gpr t 0 = 0xffff9800
  sample : MonotonicSample env root t reading

structure Asking (root a b x : X86.State σ) (n : Nat) (ra : Word) : Prop where
  args : SavedArgs root a 0x163d (n+6) ra
  prologue : CertWalk root a
  change : Binary.Change root a ((stackPtr root).toNat - 24) (stackPtr root).toNat
  call : CertClockCall a b x 0x1642
  path : CertWalk root x
  delta : Binary.Change root x ((stackPtr root).toNat - 72) (stackPtr root).toNat

theorem ask (p : Launch.Machine.Frame s 0x1630 (n+9) [ra]) :
    ∃ a b x, Asking s a b x n ra := by
  obtain ⟨a,ha,wa,ca⟩ := enter (n := n+6) p
  have pa := ha.point
  obtain ⟨b,call⟩ := (atFrame pa).call pa.bank.room 0x164 0x1642 0xffffeb22
    (pinned163d p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep (atFrame pa) (op163d p.wide) ⟨pa.rip,pa.bank.room⟩
    (pinned163d p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨x,h⟩ := certClockCall pa call cert
  have dist := ha.dist
  exact ⟨a,b,x,ha,wa,ca,h,wa.join h.cert,
    (ca.expand (by omega) (Nat.le_refl _)).then (h.delta.expand (by omega) (by omega))⟩

variable {a b x y : X86.State σ} {reading : Clock.Reading}

theorem Asking.test (p : Launch.Machine.Frame s 0x1630 (n+9) [ra]) (request : Asking s a b x n ra)
    (m : GlobalAccess s) (edge : env.syscall x y) (resp : Clock.Response x y reading) :
    ∃ t, Tested env s t (n+6) ra reading ∧ CertWalk y t := by
  have ha := request.args
  have ca := request.change
  have wa := request.prologue
  have req := request.call.request
  obtain ⟨c,hc⟩ := request.call.resume ha.point edge resp (by decide)
  have cc := hc.delta
  have answer := hc.answer
  have pc := hc.frame
  obtain ⟨t,pt,gt⟩ := checkTime pc ((m.keep ca).keep cc)
  have dist := ha.dist
  have ch : Binary.Change s c ((stackPtr s).toNat - 72) (stackPtr s).toNat :=
    (ca.expand (by omega) (Nat.le_refl _)).then (cc.expand (by omega) (by omega))
  have above : floor ≤ (stackPtr s).toNat - 72 := by have := stackBound p; omega
  have under : (stackPtr s).toNat - 72 ≤ 2^64 := by have := (stackPtr s).isLt; omega
  rw [timely,answer,loadBelow (x := deadlineAddr) (n := 64) ch (Nat.le_trans (by decide) above) under,
    loadBelow (x := finishByAddr) (n := 64) ch (Nat.le_trans (by decide) above) under] at pt
  have top : stackPtr t = stackPtr c := by change gpr t 4 = _; rw [gt]; rfl
  refine ⟨t,⟨⟨afterFrame pc pt top,
    by rw [top,hc.sp,ha.sp],by rw [top,hc.sp]; exact dist,?_,?_,?_⟩,
    ch.then (.still pt.mem),by rw [gt]; rfl,⟨x,y,(hc.path.prepend wa.forget).append pt.walk.forget,resp,
      req.pos,req.syscall,req.clockId⟩⟩,hc.cert.join pt.walk⟩
  · rw [gt]; exact (hc.saved 3 (by decide)).trans ha.length
  · rw [gt]; exact (hc.saved 14 (by decide)).trans ha.pointer
  · intro r hr
    have disj : ∀ r ∈ ([12,13,15] : List Reg), r ≠ 0 ∧ r ≠ 1 ∧ r ∈ preserved := by decide
    obtain ⟨h0,h1,ok⟩ := disj r hr
    rw [gt,setReg,ite_eq_right h0,setReg,ite_eq_right h1,hc.saved r ok,ha.kept r hr]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
