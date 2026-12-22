import Harness.Proofs.ServiceHttpCalls
import Harness.Proofs.ServiceHttpGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Launch.Machine (pushFrameStep)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j n : Nat} {vs : List Word} {w : Word}

abbrev Saved (s : X86.State σ) (i n : Nat) (vs : List Word) := Launch.Machine.Frame s i n vs

theorem savedAt (h : Saved s i n vs) : At s i :=
  ⟨h.mapped,h.ready,h.wide,h.rip⟩

theorem save [Separate σ] (h : Saved s i (n+1) vs) (j : Nat) (d : Reg) (k : Nat) {bs : Bytes}
    (pin : Slice ServiceElf.image i bs)
    (exec : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) k d))
    (writes : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) k d))
    (next : pcAt i + BitVec.ofNat 64 k = pcAt j) :
    ∃ t, Saved t j n (gpr s d :: vs) ∧ Descent s t 1 ∧
      Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat := by
  obtain ⟨t,p⟩ := ((savedAt h).site pin).pushReg h.bank.room j d k exec writes
    (by change pcAt i + BitVec.ofNat 64 (i-i) = _; rw [Nat.sub_self]; exact BitVec.add_zero _)
    (by change (bs.drop (i-i)).take _ = _; rw [Nat.sub_self,List.drop_zero,List.take_length]) next
  obtain ⟨frame,go⟩ := pushFrameStep h p.step p.ready p.rip p.keep p.sp p.slot p.mem
  have ch := Binary.store p.mem (Nat.le_trans h.bank.room.low MemoryLayout.limit_le)
  have end_ : (stackPtr t).toNat + 8 = (stackPtr s).toNat := go.rsp
  rw [← p.sp] at ch
  exact ⟨t,frame,go,ch.expand (Nat.le_refl _) (Nat.le_of_eq end_)⟩

theorem restore (h : Saved s i n (w :: vs)) (j : Nat) (d : Reg) (k : Nat) {bs : Bytes}
    (pin : Slice ServiceElf.image i bs)
    (exec : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) k d))
    (writes : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) k d))
    (next : pcAt i + BitVec.ofNat 64 k = pcAt j) :
    ∃ t, Saved t j 0 vs ∧ Restored s t d w := by
  obtain ⟨t,r,ip,p⟩ := ((savedAt h).site pin).popReg h.bank.used.1 j d k exec writes
    (by change pcAt i + BitVec.ofNat 64 (i-i) = _; rw [Nat.sub_self]; exact BitVec.add_zero _)
    (by change (bs.drop (i-i)).take _ = _; rw [Nat.sub_self,List.drop_zero,List.take_length]) next
  rw [h.bank.top] at p
  exact ⟨t,h.pop r ip p.mem p.rsp,p⟩

variable [StackModel σ]

theorem done (h : Saved s i n (w :: vs)) (target : w.toNat < memoryLimit σ)
    (pin : Slice ServiceElf.image i [0xc3]) : ∃ t, Retired s t :=
  ret ((savedAt h).site pin) h.bank.used.1 (by rw [h.bank.top]; exact target)
    (by change pcAt i + BitVec.ofNat 64 (i-i) = _; rw [Nat.sub_self]; exact BitVec.add_zero _)
    (by change (([0xc3] : Bytes).drop (i-i)).take 1 = _; rw [Nat.sub_self]; rfl)

def slots (s : X86.State σ) (ra : Word) :=
  [gpr s 3, gpr s 12, gpr s 13, gpr s 14, gpr s 15, gpr s 5, ra]

structure Entry (s t : X86.State σ) (ra : Word) : Prop where
  walk : Walk s t
  here : At t 0x1a96
  frame : floor ≤ (stackPtr t + 0x5a8).toNat ∧ Upper t (stackPtr t + 0x5a8) (slots s ra)
  rsp : stackPtr t + 0x5a8 + 48 = stackPtr s
  distance : (stackPtr t + 0x5a8).toNat + 48 = (stackPtr s).toNat
  aligned : stackPtr t = stackBuf t
  args : Keep s t [4,5]
  delta : Binary.Change s t ((stackPtr t + 0x5a8).toNat) (stackPtr s).toNat

structure Left (root s u : X86.State σ) (ra : Word) : Prop where
  walk : Walk s u
  target : u.RIP = ra
  ready : ReadyToStep u
  same : u.external = s.external
  rsp : stackPtr u = stackPtr root + 8
  saved : Kept root u
  result : gpr u 0 = (dword s 3).setWidth 64

variable {root : X86.State σ}

theorem epilogue (h : At s 0x1b97)
    (ptr : stackPtr s + 0x5a8 + 48 = stackPtr root)
    (lo : floor ≤ (stackPtr s + 0x5a8).toNat)
    (frame : Upper s (stackPtr s + 0x5a8) (slots root w))
    (target : w.toNat < memoryLimit σ) : ∃ u, Left root s u w := by
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op1b97 h.wide) 0x1b99 0
    ((dword s 3).setWidth 64) (pinned1b97 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b99 h.wide) 0x1ba0 4
    (gpr a 4 + 0x5a8) (pinned1b99 h.wide) pa.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 0x5a8 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have fb : Saved b 0x1ba0 0 (slots root w) := by
    refine ⟨pb.mapped,pb.wide,pb.ready,pb.ip,?_,?_⟩
    · rw [sp]; exact lo
    · rw [sp]; exact frame.move (.still (lo := 0) pb.mem) (Nat.le_refl _)
  obtain ⟨c,pc,sc⟩ := restore fb 0x1ba1 3 1 (pinned1ba0 h.wide)
    (op1ba0 h.wide).step (op1ba0 h.wide).writes rfl
  obtain ⟨d,pd,sd⟩ := restore pc 0x1ba3 12 2 (pinned1ba1 h.wide)
    (op1ba1 h.wide).step (op1ba1 h.wide).writes rfl
  obtain ⟨e,pe,se⟩ := restore pd 0x1ba5 13 2 (pinned1ba3 h.wide)
    (op1ba3 h.wide).step (op1ba3 h.wide).writes rfl
  obtain ⟨f,pf,sf⟩ := restore pe 0x1ba7 14 2 (pinned1ba5 h.wide)
    (op1ba5 h.wide).step (op1ba5 h.wide).writes rfl
  obtain ⟨g,pg,sg⟩ := restore pf 0x1ba9 15 2 (pinned1ba7 h.wide)
    (op1ba7 h.wide).step (op1ba7 h.wide).writes rfl
  obtain ⟨z,pz,sz⟩ := restore pg 0x1baa 5 1 (pinned1ba9 h.wide)
    (op1ba9 h.wide).step (op1ba9 h.wide).writes rfl
  obtain ⟨u,last⟩ := done pz target (pinned1baa h.wide)
  have back := ((((sc.toAscent.add sd.toAscent).add se.toAscent).add sf.toAscent).add
    sg.toAscent).add sz.toAscent
  have pop : stackPtr z = stackPtr b + 48 := back.rsp
  refine ⟨u,pb.walk.join (back.path.join (walk_one last.step)),
    last.rip.trans pz.bank.top,last.ready,last.mem.trans (back.mem.trans pb.mem),
    by rw [last.rsp,pop,sp,ptr],?_,?_⟩
  · intro j member
    rw [last.keep j (by simpa using untouchedSP member)]
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h <;> subst j
    · rw [sz.keep 3 (by decide),sg.keep 3 (by decide),sf.keep 3 (by decide),
        se.keep 3 (by decide),sd.keep 3 (by decide),sc.set]
    · exact sz.set
    · rw [sz.keep 12 (by decide),sg.keep 12 (by decide),sf.keep 12 (by decide),
        se.keep 12 (by decide),sd.set]
    · rw [sz.keep 13 (by decide),sg.keep 13 (by decide),sf.keep 13 (by decide),se.set]
    · rw [sz.keep 14 (by decide),sg.keep 14 (by decide),sf.set]
    · rw [sz.keep 15 (by decide),sg.set]
  · rw [last.keep 0 (by decide),sz.keep 0 (by decide),sg.keep 0 (by decide),
      sf.keep 0 (by decide),se.keep 0 (by decide),sd.keep 0 (by decide),
      sc.keep 0 (by decide),gb,ga]
    rfl

omit [StackModel σ] in
theorem Entry.guard (a : Entry s t w) (r : DataReadable s (gpr s 7 + 8) 4)
    (apart : (gpr s 7 + 8).toNat + 4 + 48 ≤ (stackPtr s).toNat) :
    accepted t = accepted s ∧ ∃ u, Guarded t u := by
  have key : keyLen t = keyLen s := by
    rw [keyLen,keyLen,a.args 7 (by decide)]
    apply memLoad_congr
    intro i hi
    have bound : i < 4 := hi
    unfold memByte
    rw [a.delta.other]
    left
    have := a.distance
    have big := (stackPtr s).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  constructor
  · rw [accepted,accepted,key,a.args.dword 2 (by decide)]
  · apply postGuard a.here
    rw [a.args 7 (by decide)]
    exact a.delta.read r

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
