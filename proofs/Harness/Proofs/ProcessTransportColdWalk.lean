import Harness.Proofs.ProcessTransportColdMain
import Harness.Proofs.ProcessTransportColdGuestSpec
import Harness.Proofs.ProcessTransportColdTraceSpec
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Slot.ProcessLaunch (ServiceGuest)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s a u : Slot.CPU}

private theorem editArg {i : Nat} {op : ToolsArgs.Instruction Slot.Mem}
    (h : Path s a i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice image op.off op.raw) (pre : op.pre a)
    (dst : (op.effect a).rip = pcAt next)
    (put : (op.effect a).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length a op.pre := by transport_site) :
    ∃ b, Path s b next ∧ CertStep a b ∧ gpr b = setReg (gpr a) d v := by
  obtain ⟨b,step,ready,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨b,h.next step ready (e.rip.trans dst) m,
    .ofStep h.toAt op pre pin lo (by rw [e.rip,dst]; exact endOk) step off site,
    written ?_ ?_⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro x ne
    exact e.agrees.agree (.reg x) (by
      cases f : (op.effect a).flags <;> simp [Effect.components,put,f,ne]) rfl

private theorem arguments (g : ServiceGuest r k s) :
    ∃ a b c d, Path s d 0xe ∧ stackPtr d = Code.aligned s ∧
      gpr d 6 = stackPtr s + 8 ∧ gpr d 7 = memLoad s.external (stackPtr s) 64 ∧
      CertStep s a ∧ a.RIP = pcAt 1 ∧ CertStep a b ∧ b.RIP = pcAt 5 ∧
      CertStep b c ∧ c.RIP = pcAt 0xa ∧ CertStep c d ∧
      a.external = s.external ∧ b.external = s.external ∧ c.external = s.external := by
  have h := g.installed.entry.atStart
  obtain ⟨a,step,ready,e,m⟩ := Ops.advance (i := op0 h.wide) (pinned0 h.wide) h.mapped h.ready h.ip
  have mem : a.external = s.external := m
  have sp : gpr a 4 = gpr s 4 :=
    e.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [Component.df,.rip]; simp) rfl
  have pa := h.start.next (j := 1) step ready e.rip mem
  have sa := CertStep.ofStep h (op0 h.wide) h.ip (pinned0 h.wide)
    (by decide) (by rw [pa.ip]; decide) step
  have rd : DataReadable a (gpr a 4 + 0#64) 8 := by
    rw [sp,BitVec.add_zero]
    exact g.installed.entry.stackRead.of_external_eq mem
  obtain ⟨b,pb,ab,gb⟩ := editArg (op := op1 h.wide) pa 5 7 (memLoad a.external (gpr a 4 + 0#64) 64)
    (pinned1 h.wide) ⟨pa.ip,rd⟩ rfl rfl
  obtain ⟨c,pc,bc,gc⟩ := editArg (op := op5 h.wide) pb 0xa 6 (gpr b 4 + 8)
    (pinned5 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,cd,gd⟩ := editArg (op := opa h.wide) pc 0xe 4 (gpr c 4 &&& 0xfffffffffffffff0)
    (pinneda h.wide) pc.ip rfl rfl
  refine ⟨a,b,c,d,pd,?_,?_,?_,sa,pa.ip,ab,pb.ip,bc,pc.ip,cd,mem,pb.mem,pc.mem⟩
  · change gpr d 4 = _
    rw [gd,gc,gb]
    exact congrArg (fun v => v &&& 0xfffffffffffffff0) sp
  · rw [gd,gc,gb]
    exact congrArg (fun v => v + 8) sp
  · rw [gd,gc,gb,mem,sp,BitVec.add_zero]
    rfl

theorem coldArgumentMemory (guest : ServiceGuest r k s) {b c d : Slot.CPU}
    (sa : CertStep s a) (ab : CertStep a b) (bc : CertStep b c) (cd : CertStep c d) :
    a.external = s.external ∧ b.external = a.external ∧
    c.external = b.external ∧ d.external = c.external := by
  obtain ⟨w,x,y,z,path,_,_,_,sw,_,wx,_,xy,_,yz,mw,mx,my⟩ := arguments guest
  cases CoreTransfer.deterministic sa.next sw.next
  cases CoreTransfer.deterministic ab.next wx.next
  cases CoreTransfer.deterministic bc.next xy.next
  cases CoreTransfer.deterministic cd.next yz.next
  exact ⟨mw,mx.trans mw.symm,my.trans mx.symm,path.mem.trans my.symm⟩

theorem coldTrace : ColdTrace := by
  intro r k s g
  obtain ⟨a,b,c,d,path,sp,argv,argc,sa,ia,ab,ib,bc,ic,cd,_⟩ := arguments g
  have entry := g.installed.entry
  have p : Launch.Machine.Frame d 0xe (6+1) [] :=
    ⟨path.mapped,path.wide,path.ready,path.ip,⟨by
      rw [sp]
      exact (entry.stackRoom.fewer (by decide : 6+1 ≤ 18)).move
        (.still (lo := 0) (hi := 0) path.mem),True.intro⟩⟩
  obtain ⟨u,call⟩ := path.toAt.call p.bank.room 0x4991 0x13 0x497e
    (pinnede p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep path.toAt (ope p.wide) ⟨p.rip,p.bank.room⟩ (pinnede p.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨frame,_,delta⟩ := Clock.pushedFrame p call
  have before : stackPtr d = 0x103feffc0 := by rw [sp,Code.aligned,g.sp]; rfl
  have after : stackPtr u = 0x103feffb8 := by rw [call.sp,pushAddr,before]; rfl
  rw [before] at delta
  have ch : Binary.Change s u 0x103feffb8 0x103feffc0 :=
    (Binary.Change.still path.mem).then delta
  have loads := coldLoads g.loads ch
  have live := coldBacked g.installed.live ch
  exact ⟨u,⟨frame,after,(call.keep _ (by decide)).trans argv,(call.keep _ (by decide)).trans argc,
    ch,entry.input.move ch (by decide),loads,live,.backed live,.initial loads⟩,
    a,b,c,d,sa,ia,ab,ib,bc,ic,cd,path.ip,edge⟩

private theorem firstAndRest (g : ServiceGuest r k s) :
    ∃ a u, CertStep s a ∧ CertWalk a u ∧ ColdMain r k s u := by
  obtain ⟨u,main,a,b,c,d,sa,_,ab,_,bc,_,cd,_,du⟩ := coldTrace g
  exact ⟨a,u,sa,.cons ab (.cons bc (.cons cd (.one du))),main⟩

theorem coldGuest : ColdGuest := by
  intro r k s g
  obtain ⟨a,u,first,walk,main⟩ := firstAndRest g
  exact ⟨u,.cons first walk,main⟩

theorem coldStart : ColdStart := by
  intro r k t cfg s horizon view forms guest link
  obtain ⟨a,u,first,walk,main⟩ := firstAndRest guest
  have run : Simulates r k t :=
    fun {_ _} edge => horizon.simulates view forms edge
  rcases link.stepQuiet horizon run first with done | ⟨m,lt,atArgs,head⟩
  · exact .inl done
  rcases atArgs.walkQuiet horizon run walk with done | ⟨n,le,last,rest⟩
  · exact .inl done
  exact .inr ⟨n,u,Nat.lt_of_lt_of_le lt le,last,head.join rest,main⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
