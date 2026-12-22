import Harness.Proofs.HighHttpParts

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {n k i j : Nat} {h : Fields} {xs ys : Bytes} {env : Origin}

theorem needJsonCert (q : FrameAt s 0x2079) (a : FieldSlots s h) :
    ∃ t, LocalPath s t (if h.json then 0x2083 else 0x2161) 0 := by
  have p := q.point.here
  obtain ⟨b,pb,gb,e⟩ := (ProtectedPath.start p).plain (op := op2079 p.wide) 0x207d
    (pinned2079 p.wide) ⟨p.ip,q.read 48 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op207d p.wide) 0x2161 0x2083 4
    (pinned207d p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (slot32 s 48) 0 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,a.json,testFlag] at pt
  exact ⟨t,.sameRegs q (by cases e' : h.json <;> rw [e'] at pt <;> exact pt) (gt.trans gb)⟩

theorem needModeCert (q : FrameAt s 0x2083) (a : FieldSlots s h) :
    ∃ t, LocalPath s t (if h.framing.isSome then 0x2095 else 0x2164) 0 ∧ gpr t 13 = 0 := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op2083 p.wide) 0x2086 0 ((slot32 s 52).setWidth 64)
    (pinned2083 p.wide) ⟨p.ip,q.read 52 4⟩ rfl rfl
  have r : LocalPath s b 0x2086 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,pc,gc,e⟩ := ProtectedPath.editEffect (op := op2086 p.wide) pb 0x2089 0
    ((dword b 0 ||| slot32 b 44).setWidth 64)
    (pinned2086 p.wide) ⟨pb.ip,r.here.read 44 4⟩ rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := ProtectedPath.editEffect (op := op2089 p.wide) pc 0x208f 13 0
    (pinned2089 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op208f p.wide) 0x2164 0x2095 4
    (pinned208f p.wide) pd.ip rfl rfl
  have fd : CoreTransfer.status d = CoreTransfer.status c :=
    ed.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
  have z : (CoreTransfer.status c).ZF = ((dword b 0 ||| slot32 b 44) == 0) := e.flags.2.2.2.1
  have v : dword b 0 = countedFlag h.framing := by rw [dword,gb,a.counted]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_4,fd,z,v,(r.slot q 44).1,a.chunked,testMode] at pt
  refine ⟨t,.path q ?_ (by change gpr t 4 = _; rw [gt,gd,gc,gb]; rfl)
    (by rw [gt,gd,gc,gb]; rfl),by rw [gt,gd]; rfl⟩
  cases e' : h.framing.isSome <;> rw [e'] at pt <;> exact pt

theorem selectModeCert {m : Mode} (q : FrameAt s 0x2095) (a : FieldSlots s h)
    (mode : h.framing = some m) : ∃ t, LocalPath s t (bodyStart m) 0 := by
  have p := q.point.here
  obtain ⟨b,pb,gb,e⟩ := (ProtectedPath.start p).plain (op := op2095 p.wide) 0x2099
    (pinned2095 p.wide) ⟨p.ip,q.read 44 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op2099 p.wide) 0x2176 0x209f 4
    (pinned2099 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (slot32 s 44) 0 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,a.chunked,mode] at pt
  exact ⟨t,.sameRegs q (by cases m <;> exact pt) (gt.trans gb)⟩

theorem framingCert (env : Origin) (q : FrameAt s 0x2079) (a : BlankLine s h xs k) :
    ∃ t, (Resolution env s t [] [] ∧ ∀ more, blankAnswer h xs k more = none) ∨
      ∃ m, LocalPath s t (bodyStart m) 0 ∧ BodyStart t m xs k ∧
        ∀ more, blankAnswer h xs k more = some (m,⟨xs,more,k⟩) := by
  obtain ⟨b,pb⟩ := needJsonCert q a.slots
  cases json : h.json with
  | false =>
    rw [json] at pb
    obtain ⟨t,fail⟩ := (pb.step (env := env)).reject
    exact ⟨t,.inl ⟨fail,by simp [blankAnswer,json]⟩⟩
  | true =>
    rw [json] at pb
    obtain ⟨c,pc,zero⟩ := needModeCert (h := h) pb.here
      (a.slots.move q pb.ch (Nat.le_refl _) pb.bp)
    have start := pb.then pc
    cases mode : h.framing with
    | none =>
      rw [mode] at start
      exact ⟨c,.inl ⟨start.step.fail zero,by simp [blankAnswer,mode]⟩⟩
    | some m =>
      rw [mode] at start
      obtain ⟨t,pt⟩ := selectModeCert start.here (a.slots.move q start.ch (Nat.le_refl _) start.bp) mode
      have last := start.then pt
      have fields := a.slots.move q last.ch (Nat.le_refl _) last.bp
      exact ⟨t,.inr ⟨m,last,⟨fields.output,by rw [fields.length,mode],
        fun n eq => a.valid n (by rw [mode,eq]),last.ahead a.ahead,last.count.trans a.counter,
        a.bound⟩,by simp [blankAnswer,json,mode]⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
