import Harness.Proofs.HighTextEatFinish

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {pat : Bytes} {p : Word}

structure Preparing (s t : X86.State σ) (pc : Nat) : Prop extends ProtectedPoint s t pc where
  zero : gpr t 3 = 0
  cur : gpr t 7 = gpr s 7
  right : gpr t 6 = gpr s 6
  len : dword t 2 = dword s 2

structure Comparing (s t : X86.State σ) (p : Word) (n : Nat) : Prop extends ProtectedPoint s t 0x2a3b where
  zero : gpr t 3 = 0
  cur : gpr t 15 = gpr s 7
  len1 : gpr t 12 = word n
  len2 : gpr t 14 = word n
  left : gpr t 7 = p
  right : gpr t 6 = gpr s 6
  len : gpr t 2 = word n

theorem prepare (h : Preparing s t 0x2a2c) (args : Args s p xs pat) :
    ∃ u, Comparing s u p pat.length := by
  have v := h.view args
  obtain ⟨a,pa,ga⟩ := step2a2c (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2a2f pa
  have ptr : gpr b 7 + 0 = gpr s 7 := by
    rw [gb,ga]; change gpr t 7 + 0 = _
    rw [h.cur]; exact BitVec.add_zero _
  obtain ⟨c,pc,gc⟩ := step2a32 pb
    (by rw [ptr]; exact h.saved.live.input _ pb.mem _ _ (.inl v.pointer))
  obtain ⟨d,pd,gd⟩ := step2a35 pc
  obtain ⟨u,pu,gu⟩ := step2a38 pd
  have len : (dword t 2).setWidth 64 = word pat.length := by
    rw [h.len,args.length,widen32 args.size]
  have len' : (dword c 2).setWidth 64 = word pat.length := by
    rw [dword,gc,gb,ga]; exact len
  have q := h.later pu (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
  refine ⟨u,q,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [gu,gd,gc,gb,ga]; exact h.zero
  · rw [gu,gd,gc,gb,ga]; exact h.cur
  · rw [gu,gd]; exact len'
  · rw [gu,gd,gc,gb,ga]; exact len
  · rw [gu,gd,gc,ptr,pb.mem,v.ptr]; rfl
  · rw [gu,gd,gc,gb,ga]; exact h.right
  · rw [gu,gd]; exact len'

variable [StackModel σ] [Separate σ]

theorem checkSize (site : Binary.Site code s 0x2a1a) (args : Args s p xs pat)
    (safe : SafeReturn (stackTop s)) :
    ∃ t, Preparing s t (if xs.length < pat.length then 0x2a50 else 0x2a2c) := by
  obtain ⟨a,pa,_⟩ := saveFrame site args.start
  have entry : ProtectedPoint s a 0x2a25 := ⟨⟨pa.toSite,pa.path,pa.saved,
    pa.delta.widen (by unfold Spilled Below; intros; omega),pa.sp,pa.keep _ (by decide) (by decide)⟩,pa.guard,safe⟩
  have v := entry.view args
  obtain ⟨b,pb,gb⟩ := step2a25 (PrivateCursor.start pa.toSite)
  have cur : gpr b 7 = gpr s 7 := by rw [gb]; exact pa.keep _ (by decide) (by decide)
  have len : dword b 2 = dword s 2 := by
    rw [dword,gb]; exact congrArg (BitVec.setWidth 32) (pa.keep 2 (by decide) (by decide))
  obtain ⟨c,pc,gc,fc⟩ := step2a27 pb
    (by rw [cur]; exact pa.saved.live.input _ pb.mem _ _ (.inl v.count))
  obtain ⟨t,pt,gt⟩ := step2a2a pc
  rw [fc,cur,pb.mem,v.len,len,args.length,natWord32 v.small,natWord32 args.size] at pt
  simp only [decide_eq_true_eq] at pt
  have q := entry.later pt (by rw [gt,gc,gb]; rfl) (by rw [gt,gc,gb]; rfl)
  refine ⟨t,q,?_,?_,?_,?_⟩
  · rw [gt,gc,gb,BitVec.xor_self]; rfl
  · rw [gt,gc,cur]
  · rw [gt,gc,gb]; exact pa.keep _ (by decide) (by decide)
  · rw [dword,gt,gc]; exact len

theorem test (h : Comparing s t p pat.length) (args : Args s p xs pat)
    (fits : pat.length ≤ xs.length) :
    ∃ u, Done s u p xs pat (eat xs pat) ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  have v := h.view args
  have pos := h.frame
  have room := args.start.room
  unfold Space at room
  have sp : Space t 16 := by unfold Space; omega
  have push := sp.push (by decide)
  obtain ⟨b,w⟩ := step2a3b h.toSite (h.saved.live.write (.inr (by omega)))
  have eq : (xs.take pat.length).length = pat.length := by
    rw [List.length_take,Nat.min_eq_left fits]
  have q := v.query
  have safe : ∀ i, (gpr t 6).toNat ≤ i → i < (gpr t 6).toNat + pat.length → ¬Below t 16 i := by
    rw [h.right]
    intro i lo hi
    have free := args.safe i lo hi
    unfold Below at *
    omega
  obtain ⟨c,pc,cmp⟩ := protectedCompareCall w found h.wide (Nat.lt_of_lt_of_le (by decide) h.wide)
    h.saved.live sp (xs := xs.take pat.length) (ys := pat)
    (by rw [h.left]; exact v.read.take _)
    (by rw [h.right]; exact args.pattern.move h.delta args.safe)
    (by rw [h.left,eq]; unfold Below; intros; omega)
    safe (by rw [eq]; exact h.len) eq
  have point := h.compare pc
  obtain ⟨d,pd,gd,fd⟩ := step2a40 (PrivateCursor.start pc.toSite)
  obtain ⟨u,pu,gu⟩ := step2a42 pd
  rw [fd] at pu
  have next := point.later pu (by rw [gu,gd]) (by rw [gu,gd])
  unfold eat
  split
  · rename_i same
    rw [cmp.mpr same,beq_self_eq_true] at next
    have loc : gpr u 15 = gpr s 7 := by rw [gu,gd,pc.saved 15 (by decide),h.cur]
    have size : gpr u 12 = word pat.length := by rw [gu,gd,pc.saved 12 (by decide),h.len1]
    have len : gpr u 14 = word pat.length := by rw [gu,gd,pc.saved 14 (by decide),h.len2]
    have split : xs = pat ++ xs.drop pat.length := by
      exact (List.take_append_drop pat.length xs).symm.trans (by rw [same])
    have r := next.matched (ys := xs.drop pat.length) (split ▸ args) loc size len
    exact (congrArg (fun raw => ∃ t, Done s t p raw pat (some (xs.drop pat.length)) ∧
      CertWalk s t ∧ (PrivatePC (stackTop s) → ProtectedWalk s t)) split).mpr r
  · rename_i diff
    rw [beq_eq_false_iff_ne.mpr (fun e => diff (cmp.mp e))] at next
    exact next.mismatch args (by rw [gu,gd,pc.saved 3 (by decide),h.zero])

theorem eat_ret (site : Binary.Site code s 0x2a1a) (args : Args s p xs pat)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Done s u p xs pat (eat xs pat) ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨t,h⟩ := checkSize site args safe
  by_cases short : xs.length < pat.length
  · rw [ite_eq_left short] at h
    have ne : xs.take pat.length ≠ pat := by
      intro e
      have eq := congrArg List.length e
      rw [List.length_take] at eq; omega
    rw [eat,ite_eq_right ne]
    exact h.mismatch args h.zero
  rw [ite_eq_right short] at h
  obtain ⟨u,hu⟩ := prepare h args
  exact test hu args (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat.Checked
