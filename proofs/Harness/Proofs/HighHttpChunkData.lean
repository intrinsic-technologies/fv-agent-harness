import Harness.Proofs.HighHttpChunkStore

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

def PieceCert (env : Origin) (s : Slot.CPU) (num used len n : Nat)
    (pre xs : Bytes) (k : Nat) (head : Bytes := []) :=
  ∃ t bs, (∃ written, Resolution env s t bs [] pre.length (head ++ written) ∧
    written.Sublist (xs ++ bs.flatten) ∧ ∀ more, data n ⟨xs,bs ++ more,k⟩ = none) ∨
    ∃ part ys, Fragment env s t 0x212c bs pre.length (head ++ part) ∧
      ChunkPart t num used len (pre ++ head ++ part) ys k ∧ [] ∉ bs ∧
      ∀ more, data n ⟨xs,bs ++ more,k⟩ = some (part,⟨ys,more,k⟩)

variable {head : Bytes}

theorem PieceCert.next (h : PieceCert (env.more bs) t num used len n (pre ++ head) ys k [c])
    (step : Fragment env s t 0x210e bs pre.length head) (one : OneByte xs bs (some c) ys)
    (clean : [] ∉ bs) :
    PieceCert env s num used len (n+1) pre xs k head := by
  obtain ⟨w,ds,r⟩ := h
  refine ⟨w,bs ++ ds,?_⟩
  rcases r with ⟨written,fail,sub,eq⟩|⟨part,z,run,a,ok,eq⟩
  · rw [List.length_append] at fail
    refine .inl ⟨c::written,fail.concat step,?_,fun more => ?_⟩
    · rw [List.flatten_append,← List.append_assoc,one.streamEq,List.cons_append]
      exact .cons_cons c sub
    rw [List.append_assoc,data,one]
    simp [eq]
  rw [List.length_append] at run
  refine .inr ⟨c :: part,z,step.concat run,by simpa using a,cleanAppend clean ok,fun more => ?_⟩
  rw [List.append_assoc,data,one]
  simp [eq]

theorem PieceCert.fail (r : Fragment env s t 0x21d5 bs pre.length head)
    (zero : slot32 t 64 = 0) (one : OneByte xs bs none ys) :
    PieceCert env s num used len (n+1) pre xs k head := by
  obtain ⟨u,fail⟩ := r.zeroBody zero
  exact ⟨u,bs,.inl ⟨[],by rw [List.append_nil]; exact fail,List.nil_sublist _,
    fun more => by rw [data,one]; rfl⟩⟩

theorem chunkWriteCert (env : Origin) (q : FrameAt s 0x210e)
    (a : ChunkByte s num used len pos pre xs k c) (eq : len = pos+1+n) :
    ∃ t, Fragment env s t (if n = 0 then 0x212c else 0x2117) [] pre.length [c] ∧
      ChunkPart t num used len (pre ++ [c]) xs k ∧ ChunkIndex t used len pos := by
  obtain ⟨b,r⟩ := chunkStoreCert q a (by omega)
  have run := r.run (env := env)
  have cur : ChunkIndex b used len pos :=
    ⟨by rw [r.regs]; exact a.cursor.base,by rw [r.regs]; exact a.cursor.last,
      by rw [r.regs]; exact a.cursor.idx⟩
  have part := writePart a.part r (by have := a.part.room; rw [a.prefixLen]; omega)
  obtain ⟨t,pt,gt⟩ := chunkStoredCert run.here.point.here cur eq
  have last := LocalPath.sameRegs run.here pt gt
  exact ⟨t,run.after last.step,part.move run.here last.toLocal (congrFun gt 12) (congrFun gt 13),
    ⟨by rw [gt]; exact cur.base,by rw [gt]; exact cur.last,by rw [gt]; exact cur.idx⟩⟩

theorem chunkDataLoopCert (n : Nat) (q : FrameAt s 0x210e)
    (a : ChunkByte s num used len pos pre xs k c) (eq : len = pos+1+n) (reader : Ready env s) :
    PieceCert env s num used len n pre xs k [c] := by
  induction n generalizing s pre xs c pos env with
  | zero =>
    obtain ⟨t,path,part,_⟩ := chunkWriteCert env q a eq
    exact ⟨t,[],.inr ⟨[],xs,path,by rw [List.append_nil]; exact part,by simp,fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨t,path,part,cur⟩ := chunkWriteCert env q a eq
    have q' : FrameAt t 0x2117 := path.here
    have p := q'.point.here
    obtain ⟨u,push⟩ := p.call q'.point.bank.room 0x2345 0x211c 0x229
      (pinned2117 p.wide) rfl rfl (by decide)
    have cert := CertStep.ofStep p (op2117 p.wide) ⟨p.ip,q'.point.bank.room⟩
      (pinned2117 p.wide) (by decide) (by rw [push.rip]; decide) push.step
    obtain ⟨v,bs,b,ys,r⟩ := readByte q' push cert part.ahead (reader.move path (by simp))
    have idx : (gpr v 3).toNat = pos := by rw [r.kept 3 (by decide)]; exact cur.idx
    have more : (gpr v 3).toNat+1 < (gpr v 13).toNat := by
      rw [idx,r.kept 13 (by decide),part.size]; omega
    obtain ⟨w,pw,gw⟩ := chunkNextCert r.step.here.point.here r.result more
    have last : LocalPath v w (if b.isSome then 0x210e else 0x21d5) 0 :=
      .path r.step.here pw (by change gpr w 4 = _; rw [gw]; rfl) (by rw [gw]; rfl)
    have all : Fragment env s w (if b.isSome then 0x210e else 0x21d5) bs pre.length [c] :=
      (path.then r.step).after last.step
    cases b with
    | none =>
      exact .fail all ((last.body r.step.here).size.trans (r.slots.size.trans part.zero)) r.model
    | some x =>
      have next := (readPart part r).move r.step.here last.toLocal (by rw [gw]; rfl) (by rw [gw]; rfl)
      have inc : (gpr w 3).toNat = pos+1 := by
        rw [gw]
        change (gpr v 3+1).toNat = _
        rw [BitVec.toNat_add_of_lt (by exact Nat.lt_trans more (gpr v 13).isLt),idx]; rfl
      have state : ChunkByte w num used len (pos+1) (pre ++ [c]) ys k x :=
        ⟨next,⟨by rw [gw,setReg,ite_eq_right (by decide : (14 : Reg) ≠ 3),
          r.kept 14 (by decide)]; exact cur.base,
          by rw [gw,setReg,ite_eq_right (by decide : (15 : Reg) ≠ 3),
            r.kept 15 (by decide)]; exact cur.last,inc⟩,
          by rw [gw]; exact r.result,by rw [List.length_append,List.length_singleton,a.prefixLen]; omega⟩
      exact (ih all.here state (by omega) (reader.move all (r.clean rfl))).next all r.model (r.clean rfl)

theorem chunkDataCert (q : FrameAt s 0x20f1) (a : ChunkTop s num pre xs k)
    (size : (gpr s 13).toNat = len) (pos : 0 < len)
    (room : pre.length+len ≤ bodyMax) (reader : Ready env s) :
    PieceCert env s num pre.length len len pre xs k := by
  cases len with
  | zero => omega
  | succ n =>
    have p := q.point.here
    obtain ⟨u,push⟩ := p.call q.point.bank.room 0x2345 0x20f6 0x24f
      (pinned20f1 p.wide) rfl rfl (by decide)
    have cert := CertStep.ofStep p (op20f1 p.wide) ⟨p.ip,q.point.bank.room⟩
      (pinned20f1 p.wide) (by decide) (by rw [push.rip]; decide) push.step
    obtain ⟨v,bs,b,ys,one⟩ := readByte q push cert a.ahead reader
    obtain ⟨w,pw,gw⟩ := chunkFirstCert one.step.here.point.here one.result
    have last := LocalPath.sameRegs one.step.here pw gw
    have all := one.step.after last.step
    cases b with
    | none => exact .fail (all.emptyAt pre.length) ((last.body one.step.here).size.trans (one.slots.size.trans a.zero)) one.model
    | some c =>
      have cur : ChunkTop v num pre ys k :=
        ⟨readBase a.toChunkBase one,by rw [dword,one.kept 3 (by decide)]; exact a.total⟩
      have top := cur.move one.step.here last.toLocal (congrFun gw 12) (congrFun gw 3)
      have length : (gpr w 13).toNat = n+1 := by rw [gw,one.kept 13 (by decide),size]
      obtain ⟨t,pt,start⟩ := chunkIndexCert last.here top length pos room
        (show gpr w 0 = readWord (some c) by rw [gw]; exact one.result)
      have more := all.after pt.step
      have next := chunkDataLoopCert n pt.here start (by omega) (reader.move more (one.clean rfl))
      apply PieceCert.next (c := c) _ (more.emptyAt pre.length) one.model (one.clean rfl)
      rw [List.append_nil]
      exact next

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
