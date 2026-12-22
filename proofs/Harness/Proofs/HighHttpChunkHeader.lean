import Harness.Proofs.HighHttpChunkState
import Harness.Proofs.HighHttpCalls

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

variable {s t u : Slot.CPU} {n k i j num used len pos : Nat} {env : Origin}
    {bs : List Bytes} {xs ys pre line : Bytes} {c : UInt8} {b : Option UInt8} {ans : Option Bytes}

theorem chunkLineTestCert (p : At s 0x20af) {ans : Option Bytes}
    (out : gpr s 0 = if ans.isSome then 1 else 0) :
    ∃ t, ProtectedPath s t (if ans.isSome then 0x20b7 else 0x21d5) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op20af p.wide) 0x20b1
    (pinned20af p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op20b1 p.wide) 0x21d5 0x20b7 4
    (pinned20b1 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,out] at pt
  exact ⟨t,by cases ans <;> exact pt,gt.trans ga⟩

theorem chunkMeasureCert (measure : HighLines.SizeWalk) (q : FrameAt s 0x20b7)
    (a : ChunkTop s num pre xs k) (data : LineData s line xs k) :
    ∃ t, LocalPath s t (if (sizeOfField line 16).isSome then 0x20d4 else 0x21d5) 24 ∧
      ChunkTop t num pre xs k ∧ ∀ n, sizeOfField line 16 = some n →
        (slot32 t 80).toNat = n ∧ n ≤ bodyMax := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op20b7 p.wide) 0x20be 7 lineBuf
    (pinned20b7 p.wide) p.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op20be p.wide) 0x20c3 6 16
    (pinned20be p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op20c3 p.wide) 0x20c7 2 (slotAddr c 80)
    (pinned20c3 p.wide) pc.ip rfl rfl
  have kd : Keep s d [2,6,7] := by
    intro r off; rw [gd,gc,gb]; simp at off; simp [setReg,off]
  have start : LocalPath s d 0x20c7 0 := .path q pd (kd 4 (by decide)) (kd 5 (by decide))
  have src : gpr d 7 = lineBuf := by rw [gd,gc,gb]; rfl
  have radix : (dword d 6).toNat = 16 := by rw [dword,gd,gc]; rfl
  obtain ⟨e,push⟩ := pd.toAt.call start.here.point.bank.room 0x229e 0x20cc 0x1d2
    (pinned20c7 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pd.toAt (op20c7 p.wide) ⟨pd.ip,start.here.point.bank.room⟩
    (pinned20c7 p.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨w,m⟩ := sizeFromCert (xs := line) measure start.here push cert (by decide) (by decide)
    (by rw [src]; exact (start.line data).src)
    (by rw [src]; have := data.room; have : lineBuf.toNat+8193 ≤ Secure.globalEnd := (by decide); omega)
    (by rw [radix]; decide) 80 (by rw [slotAddr,gd]; rfl)
  rw [radix] at m
  have h := m.run.here.point.here
  obtain ⟨v,pv,gv,ef⟩ := (ProtectedPath.start h).plain (op := op20cc p.wide) 0x20ce (pinned20cc p.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pv.branch (op := op20ce p.wide) 0x21d5 0x20d4 4
    (pinned20ce p.wide) pv.ip rfl rfl
  have z : (CoreTransfer.status v).ZF = ((dword w 0 &&& dword w 0) == 0) := ef.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,m.result,passedSize] at pt
  have last : LocalPath w t (if (sizeOfField line 16).isSome then 0x20d4 else 0x21d5) 0 :=
    .sameRegs m.run.here (by cases eq : sizeOfField line 16 <;> rw [eq] at pt <;> exact pt) (gt.trans gv)
  have run := ((start.widen 24).then m.run).then (last.widen 24)
  have out := (last.body m.run.here).out.trans (m.output.trans ((start.body q).out.trans a.out))
  exact ⟨t,run,⟨⟨out,(run.slot q 64).1.trans a.zero,
    by rw [dword,gt,gv,m.kept 12 (by decide),kd 12 (by decide)]; exact a.index,
    run.raw a.data a.bound,a.bound,run.ahead a.ahead,run.count.trans a.count,a.limit⟩,
    by rw [dword,gt,gv,m.kept 3 (by decide),kd 3 (by decide)]; exact a.total⟩,
    fun n ok => by rw [(last.slot m.run.here 80).1]; exact m.size n ok⟩

theorem chunkLimitCert (q : FrameAt s 0x20d4) (a : ChunkTop s num pre xs k)
    (size : (slot32 s 80).toNat = len) :
    ∃ t, LocalPath s t (if len > bodyMax - pre.length then 0x21d5 else 0x20e8) 0 ∧
      ChunkTop t num pre xs k ∧ (gpr t 13).toNat = len := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op20d4 p.wide) 0x20d8 13 ((slot32 s 80).setWidth 64)
    (pinned20d4 p.wide) ⟨p.ip,q.read 80 4⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op20d8 p.wide) 0x20dd 0 0x400000
    (pinned20d8 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op20dd p.wide) 0x20df 0
    ((dword c 0 - dword c 3).setWidth 64) (pinned20dd p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ef⟩ := pd.plain (op := op20df p.wide) 0x20e2 (pinned20df p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op20e2 p.wide) 0x21d5 0x20e8 7
    (pinned20e2 p.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 13) (dword d 0) := sameFlags ef.flags
  have req : gpr d 13 = (slot32 s 80).setWidth 64 := by rw [gd,gc,gb]; rfl
  have total : (dword c 3).toNat = pre.length := by rw [dword,gc,gb]; exact a.total
  have lim : (dword c 0).toNat = bodyMax := by rw [dword,gc]; rfl
  have left : (dword d 13).toNat = len := by rw [dword,req,Http.Cpu.low32,size]
  have right : (dword d 0).toNat = bodyMax - pre.length := by
    have sub : dword d 0 = dword c 0 - dword c 3 := by rw [dword,gd]; exact Http.Cpu.low32 _
    rw [sub,BitVec.toNat_sub,lim,total]
    have := a.bound
    unfold bodyMax at *
    omega
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,
    left,right] at pt
  have keep : Keep s t [0,13] := by
    intro r off; rw [gt,ge,gd,gc,gb]; simp at off; simp [setReg,off]
  have run : LocalPath s t (if len > bodyMax - pre.length then 0x21d5 else 0x20e8) 0 := by
    refine .path q ?_ (keep 4 (by decide)) (keep 5 (by decide))
    by_cases ok : len ≤ bodyMax - pre.length
    · rw [decide_eq_true ok] at pt; rw [ite_eq_right (Nat.not_lt_of_le ok)]; exact pt
    · rw [decide_eq_false ok] at pt; rw [ite_eq_left (Nat.lt_of_not_ge ok)]; exact pt
  refine ⟨t,run,a.move q run.toLocal (keep 12 (by decide)) (keep 3 (by decide)),?_⟩
  have := (slot32 s 80).isLt
  rw [gt,ge,req,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),size]

theorem chunkZeroCert (p : At s 0x20e8) (size : (gpr s 13).toNat = len) :
    ∃ t, ProtectedPath s t (if len = 0 then 0x21b9 else 0x20f1) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op20e8 p.wide) 0x20eb (pinned20e8 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op20eb p.wide) 0x21b9 0x20f1 4
    (pinned20eb p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((gpr s 13 &&& gpr s 13) == 0) := e.flags.2.2.2.1
  have eq : (gpr s 13 == 0) = decide (len = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,size]; rfl
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,eq] at pt
  simp only [decide_eq_true_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem chunkHeaderCert (measure : HighLines.SizeWalk) (q : FrameAt s 0x20aa)
    (a : ChunkTop s num pre xs k) (reader : Ready env s) :
    ∃ t bs, (Resolution env s t bs [] ∧
      ∀ fuel more, chunks (fuel+1) pre.length ⟨xs,bs ++ more,k⟩ = none) ∨
      ∃ len ys m, Fragment env s t (if len = 0 then 0x21b9 else 0x20f1) bs ∧
        ChunkTop t num pre ys m ∧ (gpr t 13).toNat = len ∧ pre.length+len ≤ bodyMax ∧
        ys.Sublist (xs ++ bs.flatten) ∧ [] ∉ bs ∧
        ∀ fuel more, chunks (fuel+1) pre.length ⟨xs,bs ++ more,k⟩ =
          if len = 0 then finalLine ⟨ys,more,m⟩ else positiveChunk fuel pre.length len ⟨ys,more,m⟩ := by
  have p := q.point.here
  obtain ⟨b,push⟩ := p.call q.point.bank.room 0x21ee 0x20af 0x13f
    (pinned20aa p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep p (op20aa p.wide) ⟨p.ip,q.point.bank.room⟩
    (pinned20aa p.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨c,ans,ys,m,bs,r⟩ := readLine q push cert a.ahead a.count a.limit reader
  obtain ⟨d,pd,gd⟩ := chunkLineTestCert r.step.here.point.here r.result
  have first := LocalPath.sameRegs r.step.here pd gd
  have start := r.step.after first.step
  have model := r.model
  cases ans with
  | none =>
    have zero := (q.slot r.delta.change (Nat.le_refl _) (r.kept 5 (by decide)) 64).1.trans a.zero
    obtain ⟨u,fail⟩ := start.zeroBody ((first.body r.step.here).size.trans zero)
    exact ⟨u,bs,.inl ⟨fail,fun _ _ => by rw [chunks,model]; rfl⟩⟩
  | some line =>
    have top := (lineTop a q r).move r.step.here first.toLocal (congrFun gd 12) (congrFun gd 3)
    obtain ⟨e,pe,ae,sz⟩ := chunkMeasureCert measure start.here top (first.line (r.data line rfl))
    have measured := start.after pe.step
    cases size : sizeOfField line 16 with
    | none =>
      rw [size] at measured
      obtain ⟨u,fail⟩ := measured.zeroBody ae.zero
      exact ⟨u,bs,.inl ⟨fail,fun _ _ => by rw [chunks,model]; simp [size]⟩⟩
    | some n =>
      rw [size] at measured
      obtain ⟨f,pf,af,reg⟩ := chunkLimitCert measured.here ae (sz n size).1
      have checked := measured.after pf.step
      by_cases large : n > bodyMax - pre.length
      · rw [ite_eq_left large] at checked
        obtain ⟨u,fail⟩ := checked.zeroBody af.zero
        exact ⟨u,bs,.inl ⟨fail,fun _ _ => by rw [chunks,model]; simp [size,large]⟩⟩
      rw [ite_eq_right large] at checked
      obtain ⟨t,pt,gt⟩ := chunkZeroCert checked.here.point.here reg
      have last := LocalPath.sameRegs checked.here pt gt
      refine ⟨t,bs,.inr ⟨n,ys,m,checked.after last.step,
        af.move checked.here last.toLocal (congrFun gt 12) (congrFun gt 3),by rw [gt,reg],
        by have := a.bound; omega,?_,r.clean rfl,fun fuel more => ?_⟩⟩
      · have lineOk := model []
        rw [List.append_nil,Option.map_some] at lineOk
        simpa [stream] using line_stream (n := 8193) lineOk
      rw [chunks,model]
      simp only [Option.map_some,size,ite_eq_right large]
      rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
