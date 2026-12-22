import Harness.Proofs.ServiceDecodeRememberState
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
omit [Bindings] in
theorem RememberWrites.bounds (w : RememberWrites i j) :
    0x1008a7744 ≤ j ∧ j < 0x100de79a4 := by
  rcases w with w | ⟨lt,w⟩
  · have eq : idCount.toNat = 0x1008a7744 := rfl
    unfold SpanAt at w; omega
  · have := idSlot_nat (i := i) (by omega)
    unfold SpanAt at w; omega

theorem Seen.extend (h : Seen m seen) (fresh : StringRow m i bs) (room : seen.length < 137)
    (d : Changed m m' (RememberWrites seen.length))
    (count : field32 m' idCount (seen.length+1)) (last : field32 m' (idSlot seen.length) i) :
    Seen m' (seen ++ [bs]) := by
  have eq : (seen ++ [bs]).length = seen.length+1 := by rw [List.length_append]; rfl
  have c : idCount.toNat = 0x1008a7744 := rfl
  have e := idSlot_nat (i := seen.length) (by omega)
  have off : ∀ k, 0x1008a7750 ≤ k → k < 0x100de7770 → ¬ RememberWrites seen.length k := by
    unfold RememberWrites SpanAt; intros; omega
  refine ⟨by omega,by rw [eq]; exact count,?_⟩
  intro j hj
  by_cases lt : j < seen.length
  · obtain ⟨v,slot,str⟩ := h.row j lt
    have := idSlot_nat (i := j) (by omega)
    rw [List.getElem_append_left lt]
    exact ⟨v,(d.load _ _ (by omega) (by unfold RememberWrites SpanAt; intros; omega)).trans slot,
      str.transport d off⟩
  · obtain rfl : j = seen.length := by omega
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
    exact ⟨i,last,fresh.transport d off⟩

variable [Separate σ] [StackModel σ]

theorem rememberReturn (p : Callee s t 0x46cc P)
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j)
    (result : dword t 14 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, Back s u t.external (BitVec.ofNat 64 n) ∧
      Changed s.external u.external (fun j => Spills s 9 j ∨ P j) := by
  obtain ⟨a,ha,ga⟩ := x46cc (p.site rememberFound).start
  obtain ⟨b,hb,gb⟩ := x46cf ha
  have endState : Exiting rememberCode s b 0x46d3 6 t.external (BitVec.ofNat 64 n) := by
    refine ⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,result]; exact u32_widen small
  obtain ⟨u,r⟩ := rememberRestore (p.layout off) endState
  exact ⟨u,r,r.mem.symm ▸ p.total⟩

theorem rememberSame (p : Callee s t 0x46cc Nowhere) (h : Seen s.external seen)
    (result : dword t 14 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, RememberDone s u seen seen n := by
  obtain ⟨u,r,d⟩ := rememberReturn p (by simp [Nowhere]) result small
  have ch : Changed s.external u.external (Spills s 9) :=
    d.widen (fun _ w => w.resolve_right (by simp [Nowhere]))
  exact ⟨u,by rw [r.mem]; exact r,ch.widen (fun _ h => .inl h),r.mem.symm ▸ p.names h,fun _ => ch⟩

theorem rememberInsert (p : Callee s t 0x46b1 Nowhere) (h : Seen s.external seen)
    (room : seen.length < 137) (str : StringRow s.external i bs)
    (idx : dword t 3 = BitVec.ofNat 32 i) (count : gpr t 0 = BitVec.ofNat 64 seen.length) :
    ∃ u, RememberDone s u seen (seen ++ [bs]) 1 := by
  have c : idCount.toNat = 0x1008a7744 := rfl
  have idc : (0x1008a7744 : Word) = idCount := rfl
  have sl := idSlot_nat (i := seen.length) (by omega)
  have := p.args.room.1
  obtain ⟨a,ha,ga⟩ := x46b1 (p.site rememberFound).start
  rw [count,rowStep,u32_narrow] at ga
  have pa : Callee s a 0x46b4 (RememberWrites seen.length) :=
    (p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)).widen (by simp [Nowhere])
  obtain ⟨b,wb⟩ := x46b4 (pa.site rememberFound) (pa.loaded.write (.inr (.inr (.inl (by decide)))))
  rw [idc] at wb
  obtain ⟨pb,db,reg⟩ := pa.store wb (.inr (.inr (.inl (by decide))))
    (fun _ h => .inr (.inl h)) (by decide) (by decide)
  have newCount : dword a 1 = BitVec.ofNat 32 (seen.length+1) := by rw [dword,ga]; exact low32 _
  rw [newCount] at reg
  have old : dword b 0 = BitVec.ofNat 32 seen.length := by
    have old' : gpr b 0 = BitVec.ofNat 64 seen.length := by rw [wb.regs,ga]; exact count
    rw [dword,old',u32_narrow]
  obtain ⟨d,hd,gd⟩ := x46ba (pb.site rememberFound).start
  rw [old,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x46bc hd
  have pe := pb.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = idSlot seen.length := by rw [ge,gd]; rfl
  obtain ⟨f,wf⟩ := x46c3 (pe.site rememberFound) (by rw [addr]; exact pe.loaded.write (idSlot_area room))
  rw [addr] at wf
  obtain ⟨pf,df,saved⟩ := pe.store wf (idSlot_area room)
    (fun _ h => .inr (.inr ⟨room,h⟩)) (by decide) (by decide)
  have id : dword e 3 = BitVec.ofNat 32 i := by rw [dword,ge,gd,wb.regs,ga]; exact idx
  rw [id] at saved
  rw [he.mem] at df
  have delta : Changed a.external f.external (RememberWrites seen.length) :=
    (db.widen (fun _ h => .inl h)).trans (df.widen (fun _ h => .inr ⟨room,h⟩))
  have r := (p.names h)
  have names : Seen f.external (seen ++ [bs]) :=
    (show Seen a.external seen from ha.mem.symm ▸ r).extend
      (ha.mem.symm ▸ p.string str) room delta
      ((df.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans reg) saved
  obtain ⟨g,hg,gg⟩ := x46c6 (pf.site rememberFound).start
  have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
  have off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 →
      ¬ RememberWrites seen.length j := by
    intro j lo hi w
    have := w.bounds
    omega
  obtain ⟨u,res,ch⟩ := rememberReturn (n := 1) pg off (by rw [dword,gg]; rfl) (by decide)
  refine ⟨u,by rw [res.mem]; exact res,ch,(res.mem.trans hg.mem).symm ▸ names,?_⟩
  intro eq
  have := congrArg List.length eq
  rw [List.length_append,List.length_cons,List.length_nil] at this
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Decode
