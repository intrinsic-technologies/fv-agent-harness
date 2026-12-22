import Harness.Proofs.ServiceMainStores
import Harness.Proofs.ServiceMainBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (textEnd)
variable [DataModel σ] {ra : Word}

namespace Failure

def bytes : Bytes := [0x12,0,0,0,0]

structure Stack (o s : X86.State σ) (ra : Word) : Prop where
  frame : Upper s (pushAddr o) [gpr o 5,ra]
  above : access.toNat + accessSize + 32 ≤ (pushAddr o).toNat
  sp : stackPtr s + 16 = pushAddr o
  dist : (stackPtr s).toNat + 16 = (pushAddr o).toNat
  bp : gpr s 5 = pushAddr o
  saved : ∀ r ∈ preserved, r ≠ 5 → gpr s r = gpr o r

variable {o : X86.State σ} {lo hi : Nat}

theorem Stack.move (h : Stack o s ra) (ch : Binary.Change s t lo hi)
    (limit : hi ≤ (pushAddr o).toNat) (same : stackPtr t = stackPtr s) (regs : Kept s t) :
    Stack o t ra :=
  ⟨h.frame.move ch limit,h.above,by rw [same,h.sp],by rw [same,h.dist],
    (regs _ (by decide)).trans h.bp,fun i hi ne => (regs _ hi).trans (h.saved i hi ne)⟩

theorem Stack.store [Separate σ] {n : Nat} {x : Word} {v : BitVec n} (h : Stack o s ra)
    (st : PutBlock s t j x v) (limit : x.toNat + n/8 ≤ (pushAddr o).toNat) :
    Stack o t ra :=
  h.move st.change limit (congrFun st.regs 4) (fun i _ => congrFun st.regs i)

theorem Stack.clean [StackModel σ] [Separate σ] (h : Stack o s ra)
    (w : Cleaned s t j access accessSize) : Stack o t ra := by
  have hi := h.above
  have low := h.dist
  obtain ⟨a,l,r⟩ := w.patch
  have ch := (l.expand (Nat.zero_le _) (by omega : (stackPtr s).toNat ≤ (pushAddr o).toNat)).then
    (r.expand (Nat.zero_le _) (by omega))
  exact h.move ch (Nat.le_refl _) w.rsp w.saved

structure Pending (o s : X86.State σ) (ra : Word) : Prop extends Stack o s ra where
  zero : Resident s.external access (List.replicate accessSize 0)
  le : Port.failure.used s ≤ 5
  data : Resident s.external (bump (Port.failure.base s) (Port.failure.used s))
    (bytes.drop (Port.failure.used s))

section
variable [StackModel σ] [Separate σ]

theorem prologue (h : Saved s 0x4c0f 5 [ra])
    (above : access.toNat + accessSize + 32 ≤ (pushAddr s).toNat) :
    ∃ t, Walk s t ∧ CleanFrame t 0x4c17 ∧ Stack s t ra ∧
      Binary.Change s t (pushAddr s).toNat (stackPtr s).toNat := by
  obtain ⟨a,pa,d,ch⟩ := save h 0x4c10 5 1 (pinned4c0f h.wide)
    (op4c0f h.wide).step (op4c0f h.wide).writes rfl
  obtain ⟨b,pb,gb⟩ := (savedAt pa).start.edit (op := op4c10 h.wide) 0x4c13 5
    (gpr a 4) (pinned4c10 h.wide) pa.rip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op4c13 h.wide) 0x4c17 4 (gpr b 4 - 16)
    (pinned4c13 h.wide) pb.ip rfl rfl
  have addr : stackPtr a = pushAddr s := by
    rw [pushAddr,←d.one,BitVec.add_sub_cancel]
  have sp : stackPtr t = stackPtr a - 16 := by change gpr t 4 = _; rw [gt,gb]; rfl
  have size : (stackPtr t).toNat + 16 = (pushAddr s).toNat := by
    rw [sp,addr,BitVec.toNat_sub_of_le]
    · change (pushAddr s).toNat - 16 + 16 = _; omega
    · change 16 ≤ (pushAddr s).toNat; omega
  have bank : Bank t 2 [] := by
    refine ⟨?_,True.intro⟩
    rw [sp,show (16 : Word) = 8 + 8 by rfl,←BitVec.sub_sub]
    exact pa.bank.free.2.2.2.2.2.2.move (.still (lo := 0) (hi := 0) pt.mem)
  rw [addr] at ch
  refine ⟨t,d.path.join pt.walk,⟨pt.mapped,pt.wide,pt.ready,pt.ip,bank⟩,
    ⟨?_,above,by rw [sp,BitVec.sub_add_cancel,addr],size,?_,?_⟩,
    ch.then (.still pt.mem)⟩
  · rw [←addr]; exact pa.bank.used.move (.still (lo := 0) pt.mem) (Nat.le_refl _)
  · rw [gt,gb]; exact addr
  · intro i hi ne
    have off := untouchedSP hi
    rw [gt,gb,setReg,ite_eq_right off,setReg,ite_eq_right ne]
    exact d.saved _ (by simpa using off)

omit [Separate σ] in
theorem epilogue (h : At s 0x4c68) (p : Stack o s ra) (target : ra.toNat < memoryLimit σ) :
    ∃ t, Walk s t ∧ t.RIP = ra ∧ ReadyToStep t ∧ stackPtr t = stackPtr o + 8 ∧
      Kept o t ∧ t.external = s.external := by
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op4c68 h.wide) 0x4c6c 4 (gpr s 4 + 16)
    (pinned4c68 h.wide) h.ip rfl rfl
  have sp : stackPtr a = pushAddr o := by change gpr a 4 = _; rw [ga]; exact p.sp
  have frame : Saved a 0x4c6c 0 [gpr o 5,ra] := by
    refine ⟨pa.mapped,h.wide,pa.ready,pa.ip,?_,?_⟩
    · rw [sp]
      have hi := p.above
      change floor ≤ (pushAddr o).toNat
      exact Nat.le_trans (by decide) hi
    · rw [sp]; exact p.frame.move (.still (lo := 0) pa.mem) (Nat.le_refl _)
  obtain ⟨b,pb,back⟩ := restore frame 0x4c6d 5 1 (pinned4c6c h.wide)
    (op4c6c h.wide).step (op4c6c h.wide).writes rfl
  obtain ⟨t,last⟩ := done pb target (pinned4c6d h.wide)
  refine ⟨t,pa.walk.join (back.path.join (walk_one last.step)),last.rip.trans pb.bank.top,
    last.ready,?_,?_,last.mem.trans (back.mem.trans pa.mem)⟩
  · rw [last.rsp,back.rsp,sp,pushAddr,show BitVec.ofNat 64 (8*1) = 8 by rfl,BitVec.sub_add_cancel]
  · intro i hi
    have off := untouchedSP hi
    rw [last.keep _ (by simpa using off)]
    by_cases eq : i = 5
    · subst i; exact back.set
    · rw [back.keep _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨off,eq⟩),
        ga,setReg,ite_eq_right off]
      exact p.saved i hi eq

omit [Bindings] in
private theorem delta (x : Word) {n : Nat} (h : n ≤ x.toNat) :
    (x + -BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [←BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · apply BitVec.le_def.mpr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact h

omit [StackModel σ] [Separate σ] in
private theorem pendingData (st : Stack o t ra) (zero : Port.failure.used t = 0)
    (keep : Resident t.external (pushAddr o + (-8#64)) bytes) :
    Resident t.external (bump (Port.failure.base t) (Port.failure.used t))
      (bytes.drop (Port.failure.used t)) := by
  rw [zero,bump_zero,List.drop_zero]
  change Resident t.external (gpr t 5 + (-8#64)) bytes
  rw [st.bp]; exact keep

theorem prepareFull (h : Saved s 0x4c0f 5 [ra])
    (above : access.toNat + accessSize + 32 ≤ (pushAddr s).toNat)
    (space : WritableRange s access accessSize)
    (last : DataWritable s (pushAddr s + (-4#64)) 1)
    (tag : DataWritable s (pushAddr s + (-8#64)) 4) :
    ∃ t, Walk s t ∧ At t Port.failure.top ∧ Pending s t ra ∧
      Port.failure.ready t ∧ Port.failure.used t = 0 ∧
      Binary.Change s t 0 (stackPtr s).toNat ∧
      (∀ x : Word, (x.toNat < access.toNat ∨ access.toNat + accessSize ≤ x.toNat) →
        x.toNat < 0x103ef1000 →
        0x103ef1000 + 32 ≤ (pushAddr s).toNat →
        PhysicalMemory.read t.external x = PhysicalMemory.read s.external x) := by
  obtain ⟨a,path,pa,sa,change⟩ := prologue h above
  have lo : textEnd ≤ access.toNat := by decide
  have d4 := delta (pushAddr s) (n := 4) (by omega)
  have d8 := delta (pushAddr s) (n := 8) (by omega)
  obtain ⟨b,hb,wb⟩ := failureLast (cleanAt pa) (by rw [sa.bp]; exact change.write last)
    (by rw [sa.bp]; exact Nat.le_trans lo (by omega))
  rw [sa.bp] at wb
  have sb := sa.store wb (by change (pushAddr s + (-4#64)).toNat + 1 ≤ _; omega)
  obtain ⟨c,hc,wc⟩ := failureTag hb (by rw [sb.bp]; exact wb.change.write (change.write tag))
    (by rw [sb.bp]; exact Nat.le_trans lo (by omega))
  rw [sb.bp] at wc
  have sc := sb.store wc (by change (pushAddr s + (-8#64)).toNat + 4 ≤ _; omega)
  have data : Resident c.external (pushAddr s + (-8#64)) bytes := by
    have head : Resident c.external (pushAddr s + (-8#64)) [0x12,0,0,0] :=
      wc.bytes (by decide) rfl (by decide)
    have tail : Resident b.external (pushAddr s + (-4#64)) [0] :=
      wb.bytes (by decide) rfl (by decide)
    apply head.append (b := [0])
    rw [bump,BitVec.add_assoc,show -8#64 + BitVec.ofNat 64 ([0x12,0,0,0] : Bytes).length = -4#64 by rfl]
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [bump_zero,wc.change.other _ (Or.inr (by
      change (pushAddr s + (-8#64)).toNat + 4 ≤ _
      omega))]
    simpa only [bump_zero] using tail 0 hi
  have sp : stackPtr c = stackPtr a := congrFun (wc.regs.trans wb.regs) 4
  have pc : CleanFrame c 0x4c22 := by
    refine ⟨hc.mapped,hc.wide,hc.ready,hc.ip,?_,True.intro⟩
    rw [sp]
    exact (pa.bank.free.move wb.change).move wc.change
  have dist := sc.dist
  obtain ⟨d,clean⟩ := failureErase pc (((space.move change).move wb.change).move wc.change) (by omega)
  have sd := sc.clean clean
  have len : bytes.length = 5 := rfl
  have keep := clean.kept data (by omega) (.inr (by omega)) (.inr (by omega))
  obtain ⟨t,pt,ready,zero,regs⟩ := startFailureWrite (cleanAt clean.frame)
  have st : Stack s t ra := by
    apply sd.move (Binary.Change.still (lo := 0) (hi := 0) pt.mem) (Nat.zero_le _)
    · change gpr t 4 = _; rw [regs]; rfl
    · intro r hr
      have off := (show ∀ r ∈ preserved, r ≠ 7 ∧ r ≠ 8 by decide) r hr
      rw [regs,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]
  refine ⟨t,path.join ((walk_one wb.next).join ((walk_one wc.next).join
    (clean.walk.join pt.walk))),pt.toAt,⟨st,?_,by rw [zero]; decide,?_⟩,ready,zero,?_,?_⟩
  · rw [pt.mem]; exact clean.zeroed
  · apply pendingData st zero
    rw [pt.mem]; exact keep
  · have push : (pushAddr s).toNat = (stackPtr s).toNat - 8 := by
      have bound := h.bank.free.1
      rw [pushAddr,BitVec.toNat_sub_of_le]
      · rfl
      · change 8 ≤ (stackPtr s).toNat
        exact Nat.le_trans (by decide) bound
    obtain ⟨_,left,right⟩ := clean.patch
    have upper : (pushAddr s).toNat ≤ (stackPtr s).toNat := by omega
    exact ((((change.expand (Nat.zero_le _) (Nat.le_refl _)).then
      (wb.change.expand (Nat.zero_le _) (by omega))).then
      (wc.change.expand (Nat.zero_le _) (by omega))).then
      (left.expand (Nat.zero_le _) (by omega))).then
      ((right.expand (Nat.zero_le _) (by omega)).then (.still pt.mem))
  · intro x l r high
    obtain ⟨_,left,right⟩ := clean.patch
    rw [pt.mem,right.other _ l,
      left.other _ (.inl (by omega)),wc.change.other _ (.inl (by omega)),
      wb.change.other _ (.inl (by omega)),change.other _ (.inl (by omega))]

theorem prepare (h : Saved s 0x4c0f 5 [ra])
    (above : access.toNat + accessSize + 32 ≤ (pushAddr s).toNat)
    (space : WritableRange s access accessSize)
    (last : DataWritable s (pushAddr s + (-4#64)) 1)
    (tag : DataWritable s (pushAddr s + (-8#64)) 4) :
    ∃ t, Walk s t ∧ At t Port.failure.top ∧ Pending s t ra ∧
      Port.failure.ready t ∧ Port.failure.used t = 0 := by
  obtain ⟨t,path,here,pending,ready,zero,_⟩ := prepareFull h above space last tag
  exact ⟨t,path,here,pending,ready,zero⟩

end

theorem Pending.next {a b : X86.State σ} {env : Secure.Environment σ} {bs : Bytes}
    (p : Pending o s ra) (r : Port.Result env .failure s a b t bs) :
    Pending o t ra ∧ bs = (bytes.drop (Port.failure.used s)).take bs.length := by
  have le := p.le
  have count : bytes.length = 5 := rfl
  obtain ⟨sent,size,data⟩ := r.write rfl (by
    rw [List.length_drop,count]; change 5 - _ + _ = 5; omega) p.data
  have change : Binary.Change s t 0 0 := by
    refine ⟨r.change.rights,fun x _ => r.change.other _ ?_⟩
    rw [ite_eq_right (by decide : Port.failure.fd ≠ 0),Nat.add_zero]
    omega
  have stack := p.toStack.move change (Nat.zero_le _) (r.fixed 4 (by decide))
    (fun i hi => r.fixed _ ((show ∀ r ∈ preserved, r ∉ Port.failure.modified by decide) i hi))
  refine ⟨⟨stack,?_,?_,?_⟩,sent⟩
  · intro i hi; rw [change.other _ (Or.inr (Nat.zero_le _))]; exact p.zero i hi
  · exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq size)
  · rw [List.drop_drop,←r.used] at data; exact data

end Failure
end JobChannel.HTTPS.Agent.ServiceElf.Code
