import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTrace
import Harness.Proofs.ProcessTransportConnectPrepare
import Harness.Proofs.ProcessTransportProtectedCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill

structure ConfigPath (s u : Slot.CPU) : Prop where
  stack : ∃ hi, Binary.Change s u globalEnd hi
  advance : ∀ {r : KernelRun} {k t start i : Nat} {cfg : FilterConfig} {z : Socket},
    Here r k t start i cfg z s → ServiceTrace.Run r k t → ServiceQuiet → CertQuiet →
    LowCut r k t start ∨ ∃ m, i ≤ m ∧ Here r k t start m cfg z u

variable {root s t u : Slot.CPU} {i j lo hi : Nat}

theorem ConfigPath.join (a : ConfigPath s t) (b : ConfigPath t u) : ConfigPath s u := by
  obtain ⟨x,d⟩ := a.stack
  obtain ⟨y,e⟩ := b.stack
  refine ⟨⟨max x y,(d.expand (Nat.le_refl _) (Nat.le_max_left _ _)).then
    (e.expand (Nat.le_refl _) (Nat.le_max_right _ _))⟩,?_⟩
  intro r k stop start n cfg z h run go walk
  rcases a.advance h run go walk with done|⟨l,le,next⟩
  · exact .inl done
  rcases b.advance next run go walk with done|⟨m,ge,last⟩
  · exact .inl done
  exact .inr ⟨m,Nat.le_trans le ge,last⟩

theorem ConfigPath.one (src : s.RIP = pcAt i)
    (edge : ServiceStep s t) (ip : t.RIP = pcAt j)
    (d : Binary.Change s t lo hi) (top : globalEnd ≤ lo)
    (small : (pcAt i).toNat < 0x100004c6e := by decide)
    (ordinary : ProtectedOffset j := by decide) (low : j < 0x4c6e := by decide)
    (away : pcAt i ≠ pcAt 0x90 := by decide) :
    ConfigPath s t := by
  refine ⟨⟨hi,d.expand top (Nat.le_refl _)⟩,?_⟩
  intro r k stop start n cfg z h run go _
  rcases h.service run go edge (.stack d top) (by rw [src]; exact small)
      (by rw [src]; exact away) ip ordinary low with
      done|⟨m,lt,last⟩
  · exact .inl done
  exact .inr ⟨m,Nat.le_of_lt lt,last⟩

theorem ConfigPath.copy (path : ProtectedWalk s t) (d : Binary.Change s t globalEnd hi)
    (ip : t.RIP = pcAt 0x1556) : ConfigPath s t :=
  ⟨⟨hi,d⟩,fun h run _ walk => h.walk run walk path ip⟩

theorem traceEdit {op : ToolsArgs.Instruction Slot.Mem} (h : Http.Cpu.Path root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (small : i < 0x26d6b := by decide)
    (plain : op.pre s → (siteAccess i).Valid s i op.raw.length := by intro _; exact True.intro)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.succ_pos _)
    (flow : Enough (liveOut i) (needed (pcAt next)) := by decide)
    (src : (pcAt i).toNat < 0x100004c6e := by decide)
    (ordinary : ProtectedOffset next := by decide) (low : next < 0x4c6e := by decide)
    (away : pcAt i ≠ pcAt 0x90 := by decide) :
    ∃ t, Http.Cpu.Path root t next ∧ gpr t = setReg (gpr s) d v ∧ ConfigPath s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have ip := e.rip.trans dst
  have edge := ServiceStep.ofStep h.toAt op pre pin step off small plain size pos
    (by rw [ip]; exact flow)
  have eq : t.external = s.external := m
  refine ⟨t,h.next step r ip eq,written ?_ ?_,
    .one h.ip edge ip (Binary.Change.still (hi := globalEnd) eq) (Nat.le_refl _) src ordinary low away⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

open Secure.Setup

theorem traceDestination (p : Setup.State s 0x1519) :
    ∃ t, Setup.State t 0x1546 ∧ ConfigPath s t ∧ Saved s t ∧
      gpr t 15 = stackPtr t ∧ Fields t (stackPtr t) := by
  have readLastWord := socketProfileWord p.access.policy roLastWord (by unfold Slot.Area; decide)
  obtain ⟨a,pa,ga,la⟩ := traceEdit (op := op1519 serviceNoLam) p.here.start 0x1523 0
    (memLoad s.external (pcAt 0x2d490) 64) (pinned1519 serviceNoLam) ⟨p.rip,readLastWord.1⟩ rfl rfl
    (plain := fun hp => OperandBytes.read hp.2)
  rw [readLastWord.2] at ga
  obtain ⟨b,pb,gb,lb⟩ := traceEdit (op := op1523 p.wide) pa 0x1527 15 (gpr a 5 + (-64#64))
    (pinned1523 p.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  have q := p.advance pb sp (by rw [gb,ga]; exact p.bx) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have ptr : gpr b 15 = stackPtr b := by
    rw [gb,ga]
    change gpr s 5 + (-64#64) = gpr b 4
    rw [sp,p.bp,BitVec.add_assoc,show (64 : Word) + (-64#64) = 0#64 by decide,BitVec.add_zero]; rfl
  have high := q.fit
  have last : (stackPtr b+16).toNat = (stackPtr b).toNat+16 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
  have w : DataWritable b (gpr b 15 + 16) 8 := by rw [ptr]; exact q.three
  obtain ⟨c,pc,sc,gc,dc,cc,z,_⟩ := slot (op := op1527 p.wide) q 0x152b
    (gpr b 15+16) (gpr b 0) (pinned1527 p.wide) ⟨q.rip,w⟩ rfl rfl w
    (by rw [ptr,last]; omega) (by rw [ptr,last]; omega)
  have lc := ConfigPath.one q.rip (ServiceStep.ofStep q.here (op1527 p.wide)
    ⟨q.rip,w⟩ (pinned1527 p.wide) sc (pos := by change 0 < 4; decide)
    (flow := by rw [pc.rip]; decide)) pc.rip cc (by rw [ptr,last]; have := q.top; omega)
  rw [ptr,gb,ga] at z
  have readMiddleWord := socketProfileWord pc.access.policy roMiddleWord (by unfold Slot.Area; decide)
  obtain ⟨d,pd,gd,ld⟩ := traceEdit (op := op152b serviceNoLam) pc.here.start 0x1535 0
    (memLoad c.external (pcAt 0x2d488) 64) (pinned152b serviceNoLam) ⟨pc.rip,readMiddleWord.1⟩ rfl rfl
    (plain := fun hp => OperandBytes.read hp.2)
  rw [readMiddleWord.2] at gd
  have sd : gpr d 4 = gpr c 4 := by rw [gd]; rfl
  have qd := pc.advance pd sd (by rw [gd]; exact pc.bx) (by rw [gd]; rfl) (by rw [gd]; rfl)
  have spd : stackPtr d = stackPtr b := (show stackPtr d = stackPtr c from sd).trans dc.sp
  have yd : gpr d 15 = stackPtr b := by rw [gd,gc]; exact ptr
  have mid : (stackPtr b+8).toNat = (stackPtr b).toNat+8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have wd : DataWritable d (gpr d 15 + 8) 8 := by rw [yd,← spd]; exact qd.two
  obtain ⟨e,pe,se,ge,de,ce,y,_⟩ := slot (op := op1535 p.wide) qd 0x1539
    (gpr d 15+8) (gpr d 0) (pinned1535 p.wide) ⟨qd.rip,wd⟩ rfl rfl wd
    (by rw [yd,mid,spd]; omega) (by rw [yd,mid,spd]; omega)
  have le := ConfigPath.one qd.rip (ServiceStep.ofStep qd.here (op1535 p.wide)
    ⟨qd.rip,wd⟩ (pinned1535 p.wide) se (pos := by change 0 < 4; decide)
    (flow := by rw [pe.rip]; decide)) pe.rip ce (by rw [yd,mid]; have := q.top; omega)
  rw [yd,mid] at ce
  rw [yd,gd] at y
  have readFirstWord := socketProfileWord pe.access.policy roFirstWord (by unfold Slot.Area; decide)
  obtain ⟨f,pf,gf,lf⟩ := traceEdit (op := op1539 serviceNoLam) pe.here.start 0x1543 0
    (memLoad e.external (pcAt 0x2d480) 64) (pinned1539 serviceNoLam) ⟨pe.rip,readFirstWord.1⟩ rfl rfl
    (plain := fun hp => OperandBytes.read hp.2)
  rw [readFirstWord.2] at gf
  have sf : gpr f 4 = gpr e 4 := by rw [gf]; rfl
  have qf := pe.advance pf sf (by rw [gf]; exact pe.bx) (by rw [gf]; rfl) (by rw [gf]; rfl)
  have spf : stackPtr f = stackPtr b :=
    (show stackPtr f = stackPtr e from sf).trans (de.sp.trans spd)
  have xf : gpr f 15 + 0#64 = stackPtr b := by rw [BitVec.add_zero,gf,ge]; exact yd
  have wf : DataWritable f (gpr f 15 + 0#64) 8 := by rw [xf,← spf]; exact qf.one
  obtain ⟨t,pt,st,gt,dt,ct,_,m⟩ := slot (op := op1543 p.wide) qf 0x1546
    (gpr f 15+0#64) (gpr f 0) (pinned1543 p.wide) ⟨qf.rip,wf⟩ rfl rfl wf
    (by rw [xf,spf]; omega) (by rw [xf,spf]; omega)
  have lt := ConfigPath.one qf.rip (ServiceStep.ofStep qf.here (op1543 p.wide)
    ⟨qf.rip,wf⟩ (pinned1543 p.wide) st (pos := by change 0 < 3; decide)
    (flow := by rw [pt.rip]; decide)) pt.rip ct (by rw [xf]; exact q.top)
  rw [xf] at ct
  rw [xf,gf] at m
  rw [xf] at wf
  have saved := (((((Saved.same pb.mem sp).join dc).join (.same pd.mem sd)).join de).join
    (.same pf.mem sf)).join dt
  refine ⟨t,pt,(((((la.join lb).join lc).join ld).join le).join lf).join lt,saved,?_,?_⟩
  · rw [dt.sp,spf,gt,← xf,BitVec.add_zero]
  rw [dt.sp,spf]
  refine ⟨field16 wf m,?_,?_⟩
  · rw [Secure.loadAbove (x := stackPtr b+8) (n := 64) ct (by omega) (by rw [mid]; omega),pf.mem]
    exact y
  · rw [Secure.loadAbove (x := stackPtr b+16) (n := 64) ct (by omega) (by rw [last]; omega),pf.mem,
      Secure.loadAbove (x := stackPtr b+16) (n := 64) ce (by omega) (by rw [last]; omega),pd.mem]
    exact z

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
