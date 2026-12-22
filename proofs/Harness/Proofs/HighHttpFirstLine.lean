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
    {bs : List Bytes}

theorem firstLineResultCert (h : At s 0x1bfa) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x2164 else 0x1c05) ∧
        gpr t = setReg (gpr s) 13 0 := by
  obtain ⟨z,pz,gz⟩ := (ProtectedPath.start h).edit (op := op1bfa h.wide) 0x1bfd 13
    ((dword s 13 ^^^ dword s 13).setWidth 64) (pinned1bfa h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at gz
  obtain ⟨a,pa,ga,e⟩ := pz.plain (op := op1bfd h.wide) 0x1bff
    (pinned1bfd h.wide) pz.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1bff h.wide) 0x2164 0x1c05 4
    (pinned1bff h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword z 0 &&& dword z 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  have zero : dword z 0 = dword s 0 := by rw [dword,gz]; rfl
  rw [zero] at pt
  exact ⟨t,pt,by rw [gt,ga,gz]; rfl⟩

structure StatusAcceptedCert (env : Origin) (s t : Slot.CPU)
    (xs : Bytes) (k : Nat) (bs : List Bytes) : Prop where
  step : Fragment env s t 0x1c29 bs
  model : ∀ more, readHead ⟨[],bs ++ more,0⟩ =
    headers 128 ⟨false,none,false⟩ ⟨xs,more,k⟩
  ahead : ReadAhead t xs
  count : metaCount t = k
  bound : k ≤ 65536
  scratch : slot32 t 76 = 0
  output : slot64 t 88 = rawPtr
  clean : [] ∉ bs

theorem requestLineCert (p : FrameAt s 0x1beb) (out : gpr s 7 = rawPtr)
    (a : ParserAccess s) (reader : Ready env s) :
    ∃ w t ans rest count bs, LocalPath s w 0x1bf5 24 ∧ LineRead env w t 0x1bfa [] 0 ans rest count bs ∧
      gpr t 3 = rawPtr ∧ slot32 t 76 = 0 := by
  have h := p.point.here
  obtain ⟨v,pv,gv⟩ := (ProtectedPath.start h).edit (op := op1beb h.wide) 0x1bee 3 (gpr s 7)
    (pinned1beb h.wide) h.ip rfl rfl
  have f : LocalPath s v 0x1bee 0 := .path p pv (by change gpr v 4 = _; rw [gv]; rfl) (by rw [gv]; rfl)
  obtain ⟨w,put⟩ := writeCell f.here (op := op1bee h.wide) 0x1bf5 76 (0#32)
    (pinned1bee h.wide) ⟨pv.ip,f.here.write 76 4⟩ rfl rfl
  have st := (f.widen 24).then put.run
  have point := st.here.point
  obtain ⟨u,push⟩ := point.here.call point.bank.room 0x21ee 0x1bfa 0x5f4
    (pinned1bf5 h.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep point.here (op1bf5 h.wide) ⟨point.rip,point.bank.room⟩
    (pinned1bf5 h.wide) (by decide) (by rw [push.rip]; decide) push.step
  have empty : metaCount w = 0 := by rw [st.count,metaCount,a.metaZero]; rfl
  obtain ⟨t,ans,rest,count,bs,r⟩ := readLine st.here push cert
    (st.ahead a.empty) empty (by decide) (reader.localPath st)
  have bx : gpr w 3 = rawPtr := by rw [put.put.regs,gv,out]; rfl
  have zero : slot32 t 76 = 0 :=
    (st.here.slot r.delta.change (Nat.le_refl _) (r.kept 5 (by decide)) 76).1.trans put.put.value
  exact ⟨w,t,ans,rest,count,bs,st,r,
    (r.kept 3 (by decide)).trans bx,zero⟩

theorem statusStartCert (compareLine : StatusWalk) (p : FrameAt s 0x1beb) (out : gpr s 7 = rawPtr)
    (a : ParserAccess s) (reader : Ready env s) :
    ∃ t bs, (Resolution env s t bs [] ∧ ∀ more, readHead ⟨[],bs ++ more,0⟩ = none) ∨
      ∃ xs k, StatusAcceptedCert env s t xs k bs := by
  obtain ⟨w,t,ans,xs,k,bs,local_,r,bx,id⟩ := requestLineCert p out a reader
  have full : Fragment env s t 0x1bfa bs := (local_.step (env := env)).then r.step
  obtain ⟨u,pu,gu⟩ := firstLineResultCert r.step.here.point.here
  have spu : stackPtr u = stackPtr t := by change gpr u 4 = _; rw [gu]; rfl
  have bpu : gpr u 5 = gpr t 5 := by rw [gu]; rfl
  have z : gpr u 13 = 0 := by rw [gu]; rfl
  have m := r.model
  rw [dword,r.result] at pu
  cases ans with
  | none =>
    have end_ : ProtectedPath t u 0x2164 := pu
    exact ⟨u,bs,.inl ⟨(full.later end_ spu bpu).fail z,
      by intro more; rw [readHead,m more]; rfl⟩⟩
  | some line =>
    have proceed : ProtectedPath t u 0x1c05 := pu
    have step := full.later proceed spu bpu
    have data := (r.data line rfl).same proceed.mem
    have h := step.here.point.here
    have dest : gpr u 3 = rawPtr := by rw [gu]; exact bx
    obtain ⟨v,put⟩ := writeCell step.here (op := op1c05 h.wide) 0x1c09 88 (gpr u 3)
      (pinned1c05 h.wide) ⟨h.ip,step.here.write 88 8⟩ rfl rfl
    have saved : slot64 v 88 = rawPtr := put.put.value.trans dest
    have prev : slot32 v 76 = 0 := by
      refine (put.put.other step.here 76 32).trans ?_
      rw [proceed.mem,slotAddr,bpu]; exact id
    obtain ⟨w,cmp,kept⟩ := compareLine put.run.here (put.run.line data)
    have passed := step.after put.run.step
    by_cases ok : line.take 13 = statusText
    · rw [ite_eq_left ok] at cmp
      have remaining := cmp.line (put.run.line data)
      refine ⟨w,bs,.inr ⟨xs,k,passed.after cmp.step,?_,remaining.ahead,remaining.count,
        remaining.limit,(cmp.slot put.run.here 76).1.trans prev,(cmp.slot put.run.here 88).2.trans saved,r.clean rfl⟩⟩
      intro more
      rw [readHead,m more]
      simp only [Option.map_some,ite_eq_left ok]
    rw [ite_eq_right ok] at cmp
    have zero := (kept 13 (by decide)).trans ((congrFun put.put.regs 13).trans z)
    refine ⟨w,bs,.inl ⟨(passed.after cmp.step).fail zero,?_⟩⟩
    intro more
    rw [readHead,m more]
    simp only [Option.map_some,ite_eq_right ok]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
