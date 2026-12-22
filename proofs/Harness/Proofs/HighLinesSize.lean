import Harness.Proofs.HighLinesSpec
import Harness.Proofs.HighLinesSizeBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath ProtectedWalk CertStep CertWalk SafeReturn)
open Transport.HighLines (CheckedPath SafePC ReturnPath fixedStep returnStep stackStep)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {xs : Bytes}
    {ans : Option Nat} {ra : Word} {p : Word}

structure SizeFrame (s t : X86.State σ) (ra : Word) : Prop where
  walk : CheckedPath s t (Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat)
  frame : Saved t 0x22a9 2 (sizeSlots s ra)
  distance : (stackPtr t).toNat + 40 = (stackPtr s).toNat
  keep : Keep s t [4,5]
  change : Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat

theorem sizeEntry [StackModel σ] [Separate σ] (h : Saved s 0x229e 7 [ra]) : ∃ t, SizeFrame s t ra := by
  obtain ⟨a,pa,sa,ca⟩ := save h 0x229f 5 1 (pinned229e h.wide)
    (op229e h.wide).step (op229e h.wide).writes rfl
  have edgesa := CertStep.ofStep (savedAt h) (op229e h.wide)
    ⟨h.rip,h.bank.room⟩ (pinned229e h.wide) (by decide)
    (by rw [pa.rip]; decide) sa.single
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt pa)).edit (op := op229f h.wide) 0x22a2 5
    (gpr a 4) (pinned229f h.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have fb : Saved b 0x22a2 6 [gpr s 5,ra] :=
    ⟨pb.mapped,pb.wide,pb.ready,pb.ip,pa.bank.same sp pb.mem⟩
  obtain ⟨c,pc,sc,cc⟩ := save fb 0x22a4 15 2 (pinned22a2 h.wide)
    (op22a2 h.wide).step (op22a2 h.wide).writes rfl
  have edgesc := CertStep.ofStep (savedAt fb) (op22a2 h.wide)
    ⟨fb.rip,fb.bank.room⟩ (pinned22a2 h.wide) (by decide)
    (by rw [pc.rip]; decide) sc.single
  obtain ⟨d,pd,sd,cd⟩ := save pc 0x22a6 14 2 (pinned22a4 h.wide)
    (op22a4 h.wide).step (op22a4 h.wide).writes rfl
  have edgesd := CertStep.ofStep (savedAt pc) (op22a4 h.wide)
    ⟨pc.rip,pc.bank.room⟩ (pinned22a4 h.wide) (by decide)
    (by rw [pd.rip]; decide) sd.single
  obtain ⟨e,pe,se,ce⟩ := save pd 0x22a8 12 2 (pinned22a6 h.wide)
    (op22a6 h.wide).step (op22a6 h.wide).writes rfl
  have edgese := CertStep.ofStep (savedAt pd) (op22a6 h.wide)
    ⟨pd.rip,pd.bank.room⟩ (pinned22a6 h.wide) (by decide)
    (by rw [pe.rip]; decide) se.single
  obtain ⟨t,pt,st,ct⟩ := save pe 0x22a9 3 1 (pinned22a8 h.wide)
    (op22a8 h.wide).step (op22a8 h.wide).writes rfl
  have edgest := CertStep.ofStep (savedAt pe) (op22a8 h.wide)
    ⟨pe.rip,pe.bank.room⟩ (pinned22a8 h.wide) (by decide)
    (by rw [pt.rip]; decide) st.single
  have saved : Keep s b [4,5] := by
    intro j off
    have n5 : j ≠ 5 := by simp at off; exact off.2
    rw [gb,setReg,ite_eq_right n5]
    exact sa.saved j (by simp at off ⊢; exact off.1)
  have rest := ((sc.add sd).add se).add st
  rw [se.saved 3 (by decide),sd.saved 3 (by decide),sc.saved 3 (by decide),saved 3 (by decide),
    sd.saved 12 (by decide),sc.saved 12 (by decide),saved 12 (by decide),
    sc.saved 14 (by decide),saved 14 (by decide),saved 15 (by decide)] at pt
  have a1 := sa.rsp
  have a2 := sc.rsp
  have a3 := sd.rsp
  have a4 := se.rsp
  have a5 := st.rsp
  rw [sp] at a2
  have checked : CheckedPath s t (Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) := by
    refine ⟨CertWalk.cons edgesa
      (pb.walk.join (.cons edgesc (.cons edgesd (.cons edgese (.one edgest))))),?_⟩
    intro room
    have one := (stackStep edgesa pa.rip ca (by omega)).join pb.safe
    have two := one.join (stackStep edgesc pc.rip cc (by omega))
    have three := two.join (stackStep edgesd pd.rip cd (by omega))
    have four := three.join (stackStep edgese pe.rip ce (by omega))
    exact four.join (stackStep edgest pt.rip ct (by omega))
  refine ⟨t,checked,pt,by omega,?_,?_⟩
  · intro j off
    rw [rest.saved j (by simp at off ⊢; exact off.1),saved j off]
  · exact (((((ca.expand (by omega) (Nat.le_refl _)).then (.still pb.mem)).then
      (cc.expand (by omega) (by rw [sp]; omega))).then (cd.expand (by omega) (by omega))).then
      (ce.expand (by omega) (by omega))).then (ct.expand (Nat.le_refl _) (by omega))

variable [StackModel σ]

theorem sizeLeave (h : Saved s 0x2339 0 (sizeSlots root ra)) (target : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (dist : (stackPtr s).toNat + 40 = (stackPtr root).toNat) (kept : gpr s 13 = gpr root 13) :
    ∃ u, ReturnPath s u ∧ ReadyToStep u ∧ u.RIP = ra ∧ stackPtr u = stackPtr root + 8 ∧
      Kept root u ∧ gpr u 0 = (dword s 12).setWidth 64 ∧ u.external = s.external := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start (savedAt h)).edit (op := op2339 h.wide) 0x233c 0
    ((dword s 12).setWidth 64) (pinned2339 h.wide) h.rip rfl rfl
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have fa : Saved a 0x233c 0 (sizeSlots root ra) :=
    ⟨pa.mapped,pa.wide,pa.ready,pa.ip,h.bank.same sp pa.mem⟩
  obtain ⟨b,pb,sb⟩ := restore fa 0x233d 3 1 (pinned233c h.wide)
    (op233c h.wide).step (op233c h.wide).writes rfl
  have edgesb := CertStep.ofStep (savedAt fa) (op233c h.wide)
    ⟨fa.rip,fa.bank.used.1⟩ (pinned233c h.wide) (by decide)
    (by rw [pb.rip]; decide) sb.step
  obtain ⟨c,pc,sc⟩ := restore pb 0x233f 12 2 (pinned233d h.wide)
    (op233d h.wide).step (op233d h.wide).writes rfl
  have edgesc := CertStep.ofStep (savedAt pb) (op233d h.wide)
    ⟨pb.rip,pb.bank.used.1⟩ (pinned233d h.wide) (by decide)
    (by rw [pc.rip]; decide) sc.step
  obtain ⟨d,pd,sd⟩ := restore pc 0x2341 14 2 (pinned233f h.wide)
    (op233f h.wide).step (op233f h.wide).writes rfl
  have edgesd := CertStep.ofStep (savedAt pc) (op233f h.wide)
    ⟨pc.rip,pc.bank.used.1⟩ (pinned233f h.wide) (by decide)
    (by rw [pd.rip]; decide) sd.step
  obtain ⟨e,pe,se⟩ := restore pd 0x2343 15 2 (pinned2341 h.wide)
    (op2341 h.wide).step (op2341 h.wide).writes rfl
  have edgese := CertStep.ofStep (savedAt pd) (op2341 h.wide)
    ⟨pd.rip,pd.bank.used.1⟩ (pinned2341 h.wide) (by decide)
    (by rw [pe.rip]; decide) se.step
  obtain ⟨t,pt,st⟩ := restore pe 0x2344 5 1 (pinned2343 h.wide)
    (op2343 h.wide).step (op2343 h.wide).writes rfl
  have edgest := CertStep.ofStep (savedAt pe) (op2343 h.wide)
    ⟨pe.rip,pe.bank.used.1⟩ (pinned2343 h.wide) (by decide)
    (by rw [pt.rip]; decide) st.step
  obtain ⟨u,last⟩ := done pt target (pinned2344 h.wide)
  have backEdge := CertStep.ofStep (savedAt pt) (op2344 h.wide)
    ⟨⟨pt.rip,pt.bank.used.1⟩,by rw [pt.bank.top]; exact target⟩
    (pinned2344 h.wide) (by decide) (by rw [last.rip,pt.bank.top]; exact safe.edge _) last.step
  have back := (((sb.toAscent.add sc.toAscent).add sd.toAscent).add se.toAscent).add st.toAscent
  have plus : stackPtr t = stackPtr a + 40 := back.rsp
  have same : stackPtr t = stackPtr root := by
    rw [plus,sp]
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr root).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  have pops := (((pa.safe.join (fixedStep edgesb pb.rip sb.mem)).join
    (fixedStep edgesc pc.rip sc.mem)).join (fixedStep edgesd pd.rip sd.mem)).join
    (fixedStep edgese pe.rip se.mem)
  have tail := (returnStep backEdge last.mem).before (pops.join (fixedStep edgest pt.rip st.mem))
  refine ⟨u,tail,last.ready,last.rip.trans pt.bank.top,
    by rw [last.rsp,same],?_,?_,last.mem.trans (back.mem.trans pa.mem)⟩
  · intro j member
    rw [last.keep j (by simpa using untouchedSP member)]
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h <;> subst j
    · rw [st.keep 3 (by decide),se.keep 3 (by decide),sd.keep 3 (by decide),
        sc.keep 3 (by decide),sb.set]
    · exact st.set
    · rw [st.keep 12 (by decide),se.keep 12 (by decide),sd.keep 12 (by decide),sc.set]
    · rw [st.keep 13 (by decide),se.keep 13 (by decide),sd.keep 13 (by decide),
        sc.keep 13 (by decide),sb.keep 13 (by decide),ga]; exact kept
    · rw [st.keep 14 (by decide),se.keep 14 (by decide),sd.set]
    · rw [st.keep 15 (by decide),se.set]
  · rw [last.keep 0 (by decide),st.keep 0 (by decide),se.keep 0 (by decide),
      sd.keep 0 (by decide),sc.keep 0 (by decide),sb.keep 0 (by decide),ga]
    rfl

theorem sizeMachine [Separate σ] (h : Saved s 0x229e 7 [ra]) (target : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (src : CStringAt s (gpr s 7) xs)
    (low : (gpr s 7).toNat + xs.length + 57 ≤ (stackPtr s).toNat)
    (pos : 0 < (dword s 6).toNat) (w : DataWritable s (gpr s 2) 4)
    (high : (stackPtr s).toNat + 8 ≤ (gpr s 2).toNat) :
    ∃ t, CheckedPath s t (Launch.Machine.srcEnd + 56 ≤ (stackPtr s).toNat ∧ SafePC ra) ∧
      SizeReturn s t ra (sizeOfField xs (dword s 6).toNat) := by
  obtain ⟨a,entry⟩ := sizeEntry h
  have dist := entry.distance
  have sp := (stackPtr a).isLt
  have input : CStringAt a (gpr a 7) xs := by
    rw [entry.keep 7 (by decide)]
    exact ⟨src.src.move entry.change (by rw [List.length_append,List.length_singleton]; omega)
      (by omega),src.clean⟩
  have ptr := entry.keep 2 (by decide)
  have addr := entry.keep.dword 6 (by decide)
  have write : DataWritable a (gpr a 2) 4 := by rw [ptr]; exact entry.change.write w
  have start := h.bank.free.low
  have text : Launch.Machine.textEnd ≤ floor := by decide
  obtain ⟨b,q⟩ := sizeBody entry.frame input (by rw [entry.keep 7 (by decide)]; omega)
    (by rw [addr]; exact pos) write (by rw [ptr]; omega)
  rw [addr] at q
  obtain ⟨c,ch,store⟩ := q.patch
  rw [ptr] at store
  have st := store.change (ch.write (entry.change.write w))
  have bank : Bank b 0 (sizeSlots s ra) := by
    constructor
    · rw [q.sp]; exact entry.frame.bank.free.low
    · rw [q.sp]
      exact Mover.upperBelow st (entry.frame.bank.used.move ch (Nat.le_refl _))
        (by change (stackPtr a).toNat + 48 ≤ _; omega)
  have frame : Saved b 0x2339 0 (sizeSlots s ra) :=
    ⟨q.here.mapped,q.here.wide,q.here.ready,q.here.ip,bank⟩
  obtain ⟨t,walk,ready,ip,rsp,kept,rax,m⟩ := sizeLeave frame target safe
    (by rw [q.sp]; exact dist) (q.saved.trans (entry.keep 13 (by decide)))
  have full : CheckedPath s t (Launch.Machine.srcEnd + 56 ≤ (stackPtr s).toNat ∧ SafePC ra) := by
    refine ⟨entry.walk.cert.join (q.walk.cert.join walk.cert),?_⟩
    rintro ⟨room,away⟩
    have enough : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat := by
      omega
    have sub : Launch.Machine.srcEnd + 16 ≤ (stackPtr a).toNat := by omega
    have output : Launch.Machine.srcEnd ≤ (gpr a 2).toNat := by rw [ptr]; omega
    exact ((entry.walk.guarded enough).join (q.walk.guarded ⟨sub,output⟩)).join
      (walk.guarded (by rw [ip]; exact away))
  exact ⟨t,full,full.cert.forget,ready,ip,rsp,kept,by rw [rax,q.result],
    c,(entry.change.expand (by omega) (Nat.le_refl _)).then
      (ch.expand (by omega) (by omega)),store.last m⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem sizeWalk : SizeWalk := by
  intro s ra xs p limit safe src low pos w high
  obtain ⟨t,path,ret⟩ := Http.Cpu.HighLinesMachine.sizeMachine p limit safe src low pos w high
  exact ⟨t,CleanProtectedWalk.forgetWalk path.cert,ret⟩

theorem protectedSizeAbove : ProtectedSizeAbove := by
  intro s ra xs p limit safe src low pos w high room away
  obtain ⟨t,path,ret⟩ := Http.Cpu.HighLinesMachine.sizeMachine p limit safe src low pos w high
  exact ⟨t,path.guarded ⟨room,away⟩,ret⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
