import Harness.Proofs.ProcessTransportAppEntryAnchors

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

open Secure.Setup (Iteration anchorOp anchorAt anchorPtr anchorSize)

variable {s : Slot.CPU} {first : Bool}

theorem parseRoot (tls : Rules) (p : Setup.State s 0x1434) (r : Iteration first s) :
    Run tls s (if first then 0x1434 else 0x1464) [anchorOp first] (Iteration false) := by
  obtain ⟨a,pa,pre,obj,ptr,len,flag,tab,roots⟩ := anchorArgs p r
  obtain ⟨u,c⟩ := pa.here.call pa.bank.room (anchorOp first).fn.pc 0x1449 0x23c02
    (pinned1444 p.wide) (by cases first <;> rfl) rfl (by cases first <;> decide)
  have args (access : StartAccess u) : (anchorOp first).input u := by
    have g := (c.keep 7 (by decide)).trans obj
    have b := (c.keep 6 (by decide)).trans ptr
    have n := (c.keep 2 (by decide)).trans len
    cases first
    · exact ⟨g,b,n,access.policy.source root4_pin⟩
    · exact ⟨g,b,n,access.policy.source root1_pin⟩
  have edge := ServiceStep.ofStep pa.here (op1444 p.wide) ⟨pa.rip,pa.bank.room⟩
    (pinned1444 p.wide) c.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [c.rip]; cases first <;> decide)
  apply Run.prepend _ pre
  apply invoke (anchorOp first) pa c edge (fun access _ _ => args access)
    (by cases first <;> rfl) (by decide) (by decide) (by decide) (by decide)
  intro t pt kept
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start pt.here).plain (op := op1449 p.wide) 0x144b
    (pinned1449 p.wide) pt.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op144b p.wide) 0x1602 0x1451 5
    (pinned144b p.wide) px.ip rfl rfl
  have f : cond x 5 = !(dword t 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword t 0 &&& dword t 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [f] at py
  have same := gy.trans gx
  by_cases z : dword t 0 = 0
  case neg =>
    rw [beq_eq_false_iff_ne.mpr z] at py
    obtain ⟨v,pv,gv⟩ := py.edit (op := op1602 p.wide) 0x1604 3
      ((dword y 3 ^^^ dword y 3).setWidth 64) (pinned1602 p.wide) py.ip rfl rfl
    have sp : gpr v 4 = gpr t 4 := by rw [gv,same]; rfl
    have q := pt.advance (path pv) sp (by rw [gv,BitVec.xor_self]; rfl)
      (by rw [gv,same]; rfl) (by rw [gv,same]; rfl)
    exact ⟨v,.read pv sp,.inl q⟩
  rw [z] at py
  have ok : (anchorOp first).success t := by cases first <;> exact z
  have pass := Segment.read py (congrFun same 4)
  have bit : octet y 12 = octet a 12 := by rw [octet,same,kept 12 (by decide)]; rfl
  obtain ⟨b,pb,wb,step⟩ := continueLoop (pt.same (path py) same) (bit.trans (flag.trans r.flag))
    (by rw [same,kept 13 (by decide),tab]) (by rw [same,kept 15 (by decide),roots])
  exact ⟨b,pass.join wb,.inr ⟨pb,ok,step⟩⟩

theorem bothRoots (tls : Rules) (p : Setup.State s 0x1421) :
    Run tls s 0x1464 [.r1,.r4] := by
  obtain ⟨a,pa,h,r⟩ := anchorEnter p
  apply Run.prepend _ h
  have firstPass : Run tls a 0x1434 [.r1] (Iteration false) := parseRoot tls pa r
  have both : Run tls a 0x1464 [.r1,.r4] (Iteration false) :=
    firstPass.bind (more := [.r4]) (j := 0x1464) (fun _ q iter => parseRoot tls q iter)
  intro n link ready
  rcases both link ready with done | ⟨m,u,le,last,d,same,out⟩
  · exact .inl done
  refine .inr ⟨m,u,le,last,d,same,?_⟩
  rcases out with fail | ⟨q,hist,_⟩
  · exact .inl fail
  exact .inr ⟨q,hist,trivial⟩

theorem versions (p : Setup.State s 0x1464) :
    ∃ t, Setup.State t 0x147c ∧ Segment s t ∧ gpr t 15 = configAddr ∧
      memLoad t.external configAddr 64 = 0x30400000304 := by
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start p.here).edit (op := op1464 p.wide) 0x146b 15 configAddr
    (pinned1464 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op146b p.wide) 0x1475 0 0x30400000304
    (pinned146b p.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  have q := p.advance (path pb) sp (by rw [gb,ga]; exact p.bx) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have w := q.access.config
  obtain ⟨t,pt,st,gt,ch,val⟩ := storeWord (op := op1475 p.wide) q.toPoint 0x147c configAddr
    (gpr b 0) (pinned1475 p.wide) ⟨q.rip,w⟩ rfl rfl w (by decide) (Nat.le_trans (by decide) q.top)
  have delta : Delta b t (stackPtr b).toNat := by
    refine ⟨ch.expand (by decide) (Nat.le_trans (by decide) q.top),?_⟩
    intro a ok
    apply ch.other
    unfold Secure.Protected at ok
    change a.toNat < 0x1001602c0 ∨ 0x1001602c0 + 8 ≤ a.toNat
    omega
  have flags : SameFlags b t := by
    intro a ok
    apply ch.other
    rcases ok with rfl|rfl|rfl <;> decide
  have saved := (Setup.Saved.same pb.mem sp).join (Setup.Saved.stable delta (congrFun gt 4) flags)
  have edge := ServiceStep.ofStep q.here (op1475 p.wide) ⟨q.rip,w⟩ (pinned1475 p.wide)
    st (pos := Nat.zero_lt_succ _) (flow := by rw [pt.rip]; decide)
  have store := AppSend.CleanWalk.one edge (by rw [pt.rip]; decide)
  have safe : ProtectedWrite b t := by
    refine ⟨Code.preserve ch (by decide) (by decide),configAddr.toNat,configAddr.toNat+8,
      ch.other,⟨.inr (by decide),.inl (.inr (by decide))⟩,?_⟩
    intro slot _ _ _ _
    exact LibFields.Respects.word (o := .config) (off := 0) trivial (by decide)
      (by decide) (by decide) (by decide) (fun tracked =>
        ((by decide : 0 ∉ LibFields.Object.tracked .config) tracked).elim)
  have trace : LocalPath s t := .join (.read pb.unchanged (by rw [pb.ip]; decide))
    (.versions edge safe q.rip pt.rip)
  have same := (unchanged pb.mem).trans (SameTransport.above ch (by decide))
  exact ⟨t,p.carry saved pt.ready pt.rip (by rw [gt,gb,ga]; exact p.bx)
    (by rw [gt,gb,ga]; rfl) (by rw [gt,gb,ga]; rfl),⟨trace,pb.clean.join store,saved,same⟩,
    by rw [gt,gb,ga]; rfl,by rw [val,gb]; rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
