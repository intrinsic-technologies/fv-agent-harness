import Harness.Proofs.HighHttpCountStep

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

variable {s t u : Slot.CPU} {n k i j pos : Nat} {env : Origin} {bs : List Bytes}
    {xs ys pre raw written : Bytes} {c : UInt8} {b : Option UInt8}

theorem countLoopCert (n : Nat) (q : FrameAt s 0x2190) (a : CountState s pre n c xs)
    (reader : Ready env s) (k : Nat) :
    PayloadRun env s (pre ++ [c]) (fun more => data n ⟨xs,more,k⟩) (c::xs) pre.length := by
  induction n generalizing s pre c xs env with
  | zero =>
    obtain ⟨t,r⟩ := countStoreCert env q a
    have path : Fragment env s t 0x21ae [] pre.length [c] := r.run
    obtain ⟨u,pu,_⟩ := countExitCert path.here
    rw [r.idx,r.count,ite_eq_right (by omega)] at pu
    have p := pu.here.point.here
    obtain ⟨v,pv,gv,_⟩ := (ProtectedPath.start p).plain (op := op21b3 p.wide) 0x21d5
      (pinned21b3 p.wide) p.ip rfl rfl
    have last := pu.then (LocalPath.sameRegs pu.here pv gv)
    have size : slot32 v 64 = BitVec.ofNat 32 (pre ++ [c]).length := by
      rw [(last.body path.here).size,r.slots.size,a.size,List.length_append]; rfl
    have len : (pre ++ [c]).length ≤ bodyMax := by rw [List.length_append]; exact a.bound
    obtain ⟨w,ret⟩ := (path.after last.step).trailing (last.ahead r.ahead) size
      (last.raw r.data len)
    exact ⟨w,[],[c],⟨by simpa [data,bodyOutput,complete] using ret,rfl⟩,.cons_cons c (List.nil_sublist _)⟩
  | succ n ih =>
    obtain ⟨t,r⟩ := countStoreCert env q a
    have path : Fragment env s t 0x21a1 [] pre.length [c] := r.run
    have q' := path.here
    have p := q'.point.here
    obtain ⟨u,push⟩ := p.call q'.point.bank.room 0x2345 0x21a6 0x19f
      (pinned21a1 p.wide) rfl rfl (by decide)
    have cert := CertStep.ofStep p (op21a1 p.wide) ⟨p.ip,q'.point.bank.room⟩
      (pinned21a1 p.wide) (by decide) (by rw [push.rip]; decide) push.step
    obtain ⟨v,bs,b,ys,one⟩ := readByte q' push cert r.ahead
      (reader.move path (by simp))
    obtain ⟨w,pw,gw⟩ := countNextCert one.step.here one.result
    have front : Fragment env s w (if b.isSome then 0x2190 else 0x21ae) bs pre.length [c] :=
      (path.then one.step).after pw.step
    have old : (gpr v 14).toNat = pre.length+1 := by rw [one.kept 14 (by decide)]; exact r.idx
    have total : (gpr w 3).toNat = pre.length+1+(n+1) := by
      rw [gw,setReg,ite_eq_right (by decide : (3 : Reg) ≠ 1),one.kept 3 (by decide)]
      exact r.count
    have zero : gpr w 13 = 0 := by
      rw [gw,setReg,ite_eq_right (by decide : (13 : Reg) ≠ 1),one.kept 13 (by decide)]
      exact r.clear
    have model := one.model
    cases b with
    | none =>
      have endp : FrameAt w 0x21ae := front.here
      obtain ⟨z,pz,gz⟩ := countExitCert endp
      have idx : (gpr w 14).toNat = pre.length+1 := by rw [gw]; exact old
      rw [idx,total,ite_eq_left (by omega)] at pz
      refine ⟨z,bs,[c],?_,.cons_cons c (List.nil_sublist _)⟩
      dsimp only
      rw [data,← List.append_nil bs,model,List.append_nil]
      exact ⟨(front.after pz.step).fail (by rw [gz,zero]),rfl⟩
    | some x =>
      have bound := a.bound
      have le : (pre ++ [c]).length ≤ bodyMax := by
        rw [List.length_append,List.length_singleton]; omega
      have idx : (gpr w 1).toNat = (pre ++ [c]).length+1 := by
        rw [gw,List.length_append,List.length_singleton]
        change (gpr v 14 + 1).toNat = _
        rw [BitVec.toNat_add_of_lt,old]
        · rfl
        · rw [old]; change pre.length+1+1 < 2^64; unfold bodyMax at bound; omega
      have slots := (r.slots.then one.slots).then (pw.body one.step.here)
      have len : (pre ++ [c]).length+1+n = pre.length+1+(n+1) := by
        rw [List.length_append,List.length_singleton]; omega
      have state : CountState w (pre ++ [c]) n x ys :=
        ⟨slots.out.trans a.output,by rw [slots.size,a.size,len],by rw [len,total],idx,
          zero,by rw [gw]; exact one.result,by rw [len]; exact bound,
          pw.raw (one.raw r.data le) le,pw.ahead (one.ahead x rfl)⟩
      have next := ih front.here state (reader.move front (one.clean rfl))
      rw [List.length_append] at next
      exact next.before front (by simp only [List.cons_append,model.streamEq,List.nil_append]
                                  exact .refl _) (bodyOutputByte model _ _ _)

theorem countPositiveCert (q : FrameAt s 0x2176) (a : BodyStart s (.counted n) xs k) :
    ∃ t, LocalPath s t 0x217c 0 ∧ slot32 t 64 = BitVec.ofNat 32 n := by
  have p := q.point.here
  obtain ⟨pos,bound⟩ := a.valid n rfl
  have small : n < 2^32 := Nat.lt_of_le_of_lt bound (by decide)
  have size : slot32 s 64 = BitVec.ofNat 32 n := by
    rw [lowSlot,a.length,payloadLength,← BitVec.toNat_inj,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  have nz : (slot32 s 64 == 0) = false := by
    rw [size,beq_eq_false_iff_ne,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact Nat.ne_zero_of_lt pos
  obtain ⟨b,pb,gb,e⟩ := (ProtectedPath.start p).plain (op := op2176 p.wide) 0x217a
    (pinned2176 p.wide) ⟨p.ip,q.read 64 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op217a p.wide) 0x21b5 0x217c 4
    (pinned217a p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (slot32 s 64) 0 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,nz] at pt
  have run := LocalPath.sameRegs q pt (gt.trans gb)
  exact ⟨t,run,(run.body q).size.trans size⟩

theorem countFirstCert (q : FrameAt s 0x2181) (ans : gpr s 0 = readWord b) :
    ∃ t, LocalPath s t (if b.isSome then 0x2188 else 0x2164) 0 ∧
      gpr t 13 = 0 ∧ gpr t 0 = readWord b := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2181 p.wide) 0x2184 13
    ((dword s 13 ^^^ dword s 13).setWidth 64) (pinned2181 p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at ga
  obtain ⟨d,pd,gd,e⟩ := pa.plain (op := op2184 p.wide) 0x2186
    (pinned2184 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op2186 p.wide) 0x2164 0x2188 8
    (pinned2186 p.wide) pd.ip rfl rfl
  have f : (CoreTransfer.status d).SF = (dword a 0 &&& dword a 0).msb := e.flags.2.2.2.2.1
  have v : gpr a 0 = readWord b := by rw [ga]; exact ans
  rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self,dword,v,readSign] at pt
  refine ⟨t,.path q ?_ (by change gpr t 4 = _; rw [gt,gd,ga]; rfl) (by rw [gt,gd,ga]; rfl),
    by rw [gt,gd,ga]; rfl,by rw [gt,gd,v]⟩
  cases b <;> exact pt

theorem countInitCert (q : FrameAt s 0x2188) (out : slot64 s 88 = rawPtr)
    (size : slot32 s 64 = BitVec.ofNat 32 (n+1)) (bound : n+1 ≤ bodyMax)
    (zero : gpr s 13 = 0) (ans : gpr s 0 = readWord (some c)) (ahead : ReadAhead s xs) :
    ∃ t, LocalPath s t 0x2190 0 ∧ CountState t [] n c xs := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2188 p.wide) 0x218b 3 ((slot32 s 64).setWidth 64)
    (pinned2188 p.wide) ⟨p.ip,q.read 64 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op218b p.wide) 0x2190 1 1 (pinned218b p.wide) pa.ip rfl rfl
  have last : LocalPath s t 0x2190 0 := .path q pt
    (by change gpr t 4 = _; rw [gt,ga]; rfl) (by rw [gt,ga]; rfl)
  have len : ([] : Bytes).length+1+n = n+1 := Nat.add_comm _ _
  refine ⟨t,last,(last.body q).out.trans out,by rw [len,(last.body q).size,size],?_,
    by rw [gt]; rfl,by rw [gt,ga]; exact zero,by rw [gt,ga]; exact ans,
    by rw [len]; exact bound,by intro i lt; simp at lt,last.ahead ahead⟩
  rw [gt,ga,size,len]
  change ((BitVec.ofNat 32 (n+1)).setWidth 64).toNat = _
  have small : n+1 < 2^32 := Nat.lt_of_le_of_lt bound (by decide)
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega)]

theorem countedBodyCert (q : FrameAt s 0x2176)
    (a : BodyStart s (.counted n) xs k) (reader : Ready env s) :
    PayloadRun env s [] (fun more => data n ⟨xs,more,k⟩) xs := by
  obtain ⟨pos,bound⟩ := a.valid n rfl
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨t,pt,size⟩ := countPositiveCert q a
    have p := pt.here.point.here
    obtain ⟨u,push⟩ := p.call pt.here.point.bank.room 0x2345 0x2181 0x1c4
      (pinned217c p.wide) rfl rfl (by decide)
    have cert := CertStep.ofStep p (op217c p.wide) ⟨p.ip,pt.here.point.bank.room⟩
      (pinned217c p.wide) (by decide) (by rw [push.rip]; decide) push.step
    obtain ⟨v,bs,b,ys,one⟩ := readByte pt.here push cert (pt.ahead a.ahead) (reader.localPath pt)
    obtain ⟨w,pw,zero,val⟩ := countFirstCert one.step.here one.result
    have run : Fragment env s w (if b.isSome then 0x2188 else 0x2164) bs :=
      ((pt.step (env := env)).then one.step).after pw.step
    have model := one.model
    cases b with
    | none =>
      refine ⟨w,bs,[],?_,List.nil_sublist _⟩
      dsimp only
      rw [data,← List.append_nil bs,model,List.append_nil]
      exact ⟨run.fail zero,rfl⟩
    | some c =>
      have slots := one.slots.then (pw.body one.step.here)
      obtain ⟨z,pz,start⟩ := countInitCert run.here (slots.out.trans ((pt.body q).out.trans a.output))
        (slots.size.trans size) bound zero val (pw.ahead (one.ahead c rfl))
      have path := run.after pz.step
      have ready := reader.move path (one.clean rfl)
      exact (countLoopCert n pz.here start ready k).before path
        (by rw [model.streamEq,List.nil_append]; exact .refl _) (bodyOutputByte model _ _ _)

theorem countedWalk : CountedWalk := by
  intro env s n k xs q start reader
  exact countedBodyCert q start reader

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
