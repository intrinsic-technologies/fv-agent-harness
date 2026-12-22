import Harness.Proofs.HighHttpChunkState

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
open Ulib (cByte byteEq)

variable {s t u : Slot.CPU} {n k i j num used len pos : Nat} {env : Origin}
    {bs : List Bytes} {xs ys pre line : Bytes} {c : UInt8} {b : Option UInt8} {ans : Option Bytes}

theorem chunkCRCert (p : At s 0x2131) (ans : gpr s 0 = readWord b) :
    ∃ t, ProtectedPath s t (if b = some 13 then 0x213a else 0x21d5) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op2131 p.wide) 0x2134
    (pinned2131 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op2134 p.wide) 0x21d5 0x213a 5
    (pinned2134 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (dword s 0) 13 := sameFlags e.flags
  have eq : ((readWord b).setWidth 32 == 13) = decide (b = some 13) := by
    cases b with
    | none => rfl
    | some x => clear ans; revert x; decide
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,dword,ans,eq] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases ok : b = some 13
  · rw [decide_eq_true ok] at pt; rw [ite_eq_left ok]; exact pt
  · rw [decide_eq_false ok] at pt; rw [ite_eq_right ok]; exact pt

theorem chunkLFCert (p : At s 0x213f) (ans : gpr s 0 = readWord b) :
    ∃ t, ProtectedPath s t (if b = some 10 then 0x2148 else 0x21d5) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op213f p.wide) 0x2142
    (pinned213f p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op2142 p.wide) 0x21d5 0x2148 5
    (pinned2142 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (dword s 0) 10 := sameFlags e.flags
  have eq : ((readWord b).setWidth 32 == 10) = decide (b = some 10) := by
    cases b with
    | none => rfl
    | some x => clear ans; revert x; decide
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,dword,ans,eq] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases ok : b = some 10
  · rw [decide_eq_true ok] at pt; rw [ite_eq_left ok]; exact pt
  · rw [decide_eq_false ok] at pt; rw [ite_eq_right ok]; exact pt

theorem chunkDelimiterCert (q : FrameAt s 0x212c)
    (a : ChunkPart s num used len pre xs k) (reader : Ready env s) :
    ∃ t bs, (Resolution env s t bs [] ∧ ∀ more f, delimit f ⟨xs,bs ++ more,k⟩ = none) ∨
      ∃ ys, Fragment env s t 0x2148 bs ∧ ChunkPart t num used len pre ys k ∧
        ys.Sublist (xs ++ bs.flatten) ∧ [] ∉ bs ∧ ∀ more f, delimit f ⟨xs,bs ++ more,k⟩ = f ⟨ys,more,k⟩ := by
  have p := q.point.here
  obtain ⟨u,push⟩ := p.call q.point.bank.room 0x2345 0x2131 0x214
    (pinned212c p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep p (op212c p.wide) ⟨p.ip,q.point.bank.room⟩
    (pinned212c p.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨v,bs,b,ys,one⟩ := readByte q push cert a.ahead reader
  obtain ⟨w,pw,gw⟩ := chunkCRCert one.step.here.point.here one.result
  have first := LocalPath.sameRegs one.step.here pw gw
  have front := one.step.after first.step
  have model := one.model
  by_cases cr : b = some 13
  case neg =>
    rw [ite_eq_right cr] at front
    obtain ⟨t,fail⟩ := front.zeroBody ((first.body one.step.here).size.trans (one.slots.size.trans a.zero))
    refine ⟨t,bs,.inl ⟨fail,fun more f => ?_⟩⟩
    rw [delimit,model]
    cases b with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      split
      · rename_i heq; exact False.elim (cr (congrArg some (congrArg Prod.fst (Option.some.inj heq))))
      · rfl
  subst b
  rw [ite_eq_left rfl] at front
  have cur := (readPart a one).move one.step.here first.toLocal (congrFun gw 12) (congrFun gw 13)
  have h := front.here.point.here
  obtain ⟨l,call⟩ := h.call front.here.point.bank.room 0x2345 0x213f 0x206
    (pinned213a p.wide) rfl rfl (by decide)
  have other := CertStep.ofStep h (op213a p.wide) ⟨h.ip,front.here.point.bank.room⟩
    (pinned213a p.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨m,ds,d,zs,two⟩ := readByte front.here call other cur.ahead (reader.move front (one.clean rfl))
  obtain ⟨t,pt,gt⟩ := chunkLFCert two.step.here.point.here two.result
  have last := LocalPath.sameRegs two.step.here pt gt
  have run := (front.then two.step).after last.step
  have next := two.model
  by_cases lf : d = some 10
  · subst d
    rw [ite_eq_left rfl] at run
    exact ⟨t,bs ++ ds,.inr ⟨zs,run,
      (readPart cur two).move two.step.here last.toLocal (congrFun gt 12) (congrFun gt 13),
      by rw [List.flatten_append,← List.append_assoc,model.streamEq,List.cons_append,next.streamEq]
         exact .cons _ (.cons _ (.refl _)),
      cleanAppend (one.clean rfl) (two.clean rfl),
      fun more f => by rw [List.append_assoc,delimit,model]; simp only [Option.map_some]; rw [next]; rfl⟩⟩
  rw [ite_eq_right lf] at run
  obtain ⟨u,fail⟩ := run.zeroBody ((last.body two.step.here).size.trans (two.slots.size.trans cur.zero))
  refine ⟨u,bs ++ ds,.inl ⟨fail,fun more f => ?_⟩⟩
  rw [List.append_assoc,delimit,model]
  simp only [Option.map_some]
  rw [next]
  cases d with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    split
    · rename_i heq; exact False.elim (lf (congrArg some (congrArg Prod.fst (Option.some.inj heq))))
    · rfl

theorem finalLineValueCert (q : FrameAt s 0x21be)
    (out : gpr s 0 = if ans.isSome then 1 else 0)
    (line : ∀ v, ans = some v → ToolsArgs.CStringAt s lineBuf v) :
    ∃ t, LocalPath s t 0x21d1 0 ∧ dword t 0 = if ans = some [] then dword s 3 else 0 := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op21be p.wide) 0x21c0 1
    ((dword s 1 ^^^ dword s 1).setWidth 64) (pinned21be p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at ga
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op21c0 p.wide) 0x21c7
    (pinned21c0 p.wide) ⟨pa.ip,(q.space.read 0 (by decide)).of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pb.edit (op := op21c7 p.wide) 0x21ca 3
    ((if cond b 5 then dword b 1 else dword b 3).setWidth 64) (pinned21c7 p.wide) pb.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op21ca p.wide) 0x21cc
    (pinned21ca p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op21cc p.wide) 0x21cf 3
    ((if cond e 4 then dword e 0 else dword e 3).setWidth 64) (pinned21cc p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op21cf p.wide) 0x21d1 0 ((dword f 3).setWidth 64)
    (pinned21cf p.wide) pf.ip rfl rfl
  have keep : Keep s t [0,1,3] := by
    intro r off; rw [gt,gf,ge,gd,gb,ga]; simp at off; simp [setReg,off]
  have fb : CoreTransfer.status b = cmpSpec (memLoad a.external (lineBuf+0) 8) 0 := sameFlags eb.flags
  have z : (CoreTransfer.status e).ZF = ((dword d 0 &&& dword d 0) == 0) := ee.flags.2.2.2.1
  have zero : dword b 1 = 0 := by rw [dword,gb,ga]; rfl
  have total : dword b 3 = dword s 3 := by rw [dword,gb,ga]; rfl
  have eax : dword d 0 = (if ans.isSome then (1 : Word) else 0).setWidth 32 := by
    rw [dword,gd,gb,ga,← out]; rfl
  have ret : dword t 0 = dword f 3 := by rw [dword,gt]; exact Http.Cpu.low32 _
  have r : dword f 3 = if cond e 4 then dword e 0 else dword e 3 := by
    rw [dword,gf]; exact Http.Cpu.low32 _
  have v : dword e 3 = if cond b 5 then dword b 1 else dword b 3 := by
    rw [dword,ge,gd]; exact Http.Cpu.low32 _
  have ed : dword e 0 = dword d 0 := by rw [dword,ge]; rfl
  refine ⟨t,.path q pt (keep 4 (by decide)) (keep 5 (by decide)),?_⟩
  rw [ret,r,v,ed,CoreTransfer.cond,CoreTransfer.cond,condHolds_4,condHolds_5,z,BitVec.and_self,
    eax,fb,cmpSpec_ZF,zero,total,pa.mem]
  cases ans with
  | none => rfl
  | some l =>
    have src := line l rfl
    rw [(cByte src).2,byteEq]
    cases l with
    | nil => rfl
    | cons x xs =>
      have nz : x ≠ 0 := fun eq => src.clean (List.mem_cons.mpr (.inl eq.symm))
      rw [List.headD_cons,decide_eq_false nz]; rfl

theorem zeroChunkCert (q : FrameAt s 0x21b9)
    (a : ChunkTop s num pre xs k) (reader : Ready env s) :
    PayloadRun env s pre (fun more => finalLine ⟨xs,more,k⟩) xs := by
  have p := q.point.here
  obtain ⟨b,push⟩ := p.call q.point.bank.room 0x21ee 0x21be 0x30
    (pinned21b9 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep p (op21b9 p.wide) ⟨p.ip,q.point.bank.room⟩
    (pinned21b9 p.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨d,ans,ys,m,bs,r⟩ := readLine q push cert a.ahead a.count a.limit reader
  obtain ⟨e,pe,val⟩ := finalLineValueCert r.step.here r.result (fun v ok => (r.data v ok).src)
  obtain ⟨t,w,save⟩ := saveCountCert pe.here
  have last := (pe.widen 40).then w
  have run := (r.step.after last.step).emptyAt pre.length
  have model := r.model []
  rw [List.append_nil] at model
  rw [val] at save
  by_cases ok : ans = some []
  · subst ans
    have cur := lineTop a q r
    rw [ite_eq_left rfl] at save
    have size : slot32 t 64 = BitVec.ofNat 32 pre.length := by
      rw [save,← cur.total,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨u,done⟩ := run.trailing (last.ahead cur.ahead) size (last.raw cur.data cur.bound)
    refine ⟨u,bs,[],?_,List.nil_sublist _⟩
    dsimp only
    rw [finalLine,model]
    exact ⟨by simpa [bodyOutput,complete] using done,rfl⟩
  rw [ite_eq_right ok] at save
  obtain ⟨u,fail⟩ := run.zeroBody save
  refine ⟨u,bs,[],?_,List.nil_sublist _⟩
  dsimp only
  rw [finalLine,model]
  cases ans with
  | none => exact ⟨fail,rfl⟩
  | some l =>
    cases l with
    | nil => contradiction
    | cons _ _ => exact ⟨fail,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
