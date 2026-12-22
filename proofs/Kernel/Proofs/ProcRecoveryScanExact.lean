import Kernel.Proofs.ProcRecoveryScanRun

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def accG (m : Ram) (entry : Addr) : Nat → Acc
  | 0 => Acc.empty
  | k+1 => if phType m (phAt k) = 1 then (accG m entry k).update entry m k else accG m entry k

structure GPrefixA (s src info entry : Addr) (n : BitVec 16) (m : Ram) (i : Nat) (x : View) :
    Prop where
  position : if i = n.toNat then End s info false x else Head s src info n i x
  fixed : Fixed s src entry n x.ram
  values : Values s (accG m entry i) x.ram
  bounds : (accG m entry i).Bounds entry i
  good : ∀ k, k < i → ¬ rowStops src m k
  frame : Frame (outside s) m x.ram

variable {s ret src info entry : Addr} {n : BitVec 16} {m : Ram} {i : Nat} {x z : View}

theorem gcycleA (h : Validate.Caller s ret src info z) (small : n.toNat ≤ 16) (hi : i < n.toNat)
    (p : GPrefixA s src info entry n m i x) :
    Cert (rowCostG src m i) x (fun y =>
      (¬ rowStops src m i ∧ GPrefixA s src info entry n m (i+1) y) ∨
      (rowStops src m i ∧ End s info true y ∧ Frame (outside s) m y.ram)) := by
  have fr := scratch_frame h.low p.frame
  have hi16 : i < 16 := by omega
  obtain ⟨ty,_,va,_,ms⟩ := row_frame fr i hi16
  have upd : (accG m entry i).update entry x.ram i = (accG m entry i).update entry m i := by
    simp only [Acc.update,Check.endVal,va,ms]
  have sz : elfSrcSize x.ram src = elfSrcSize m src := by
    refine size_frame (p.frame.mono ?_) h.input.2.1 h.input.1
    intro q a
    have := h.afterSp
    have := h.separate
    unfold outside Window
    unfold Window at a
    omega
  have cv := check_rows fr hi16 (elfSrcSize m src)
  have c : Head s src info n i x := by
    have pos := p.position
    rw [ite_eq_right (Nat.ne_of_lt hi)] at pos
    exact pos
  have values := p.values
  have bounds := p.bounds
  by_cases bad : phType m (phAt i) = 2 ∨ phType m (phAt i) = 3
  · rw [rowCostG,ite_eq_left bad]
    refine (rejectRow c hi16 (by rw [ty]; exact bad)).weaken fun y q => .inr ⟨.inl bad,q.1,?_⟩
    rw [q.2]
    exact p.frame
  by_cases load : phType m (phAt i) = 1
  · by_cases v : Check.valid m (phAt i) (elfSrcSize m src) = true
    · rw [rowCostG,ite_eq_right bad,ite_eq_left load,ite_eq_left v]
      have valid : PhdrValid x.ram (phAt i) (elfSrcSize x.ram src) :=
        (Check.valid_iff _ _ _).mp (by rw [sz,cv.2]; exact v)
      have nostop : ¬ rowStops src m i := by
        rintro (b | ⟨_,f⟩)
        · exact bad b
        · rw [v] at f
          exact Bool.noConfusion f
      refine (loadRow h c p.fixed values hi small (by rw [ty]; exact load) valid).weaken
        fun y q => .inl ⟨nostop,q.next,q.fixed,?_,?_,?_,p.frame.trans q.frame⟩
      · rw [accG,ite_eq_left load,← upd]
        exact q.values
      · rw [accG,ite_eq_left load,← upd]
        exact bounds.update valid
      intro k hk
      by_cases lt : k < i
      · exact p.good k lt
      · have : k = i := by omega
        rw [this]
        exact nostop
    · have vf : Check.valid m (phAt i) (elfSrcSize m src) = false := by simpa using v
      rw [rowCostG,ite_eq_right bad,ite_eq_left load,ite_eq_right v]
      refine (dispatch c hi16 (by rw [ty,load]; decide) (by rw [ty,load]; decide)).bind
        (m := 6 + Check.cost m (phAt i) (elfSrcSize m src) + 10) fun y r => ?_
      have pc : y.pc = 0x2060b0 := by rw [r.ip,ite_eq_left (by rw [ty]; exact load)]
      have ck := checkRow h r.toCursor pc hi16
      have pf : Frame ProcRecovery.scratch x.ram (prepared s x.ram) := by
        have := h.low
        have := h.high
        have e103 : (s+103).toNat = s.toNat+103 := addr_sum s 103 (by omega)
        have e48 : (s+48).toNat = s.toNat+48 := addr_sum s 48 (by omega)
        have e24 : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
        unfold prepared
        refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
          (Frame.refl _) ?_ ?_) ?_ ?_) ?_ ?_
        all_goals first
          | omega
          | (intro q hq lo hi
             unfold ProcRecovery.scratch Window at hq
             omega)
      have ce : checkCost s src i y.ram = 6 + Check.cost m (phAt i) (elfSrcSize m src) := by
        unfold checkCost
        rw [r.mem,sz,(check_rows (fr.trans pf) hi16 (elfSrcSize m src)).1]
      rw [ce] at ck
      refine ck.bind (m := 10) fun y2 q => ?_
      have okf : Check.valid y.ram (phAt i) (elfSrcSize y.ram src) = false := by
        rw [r.mem,sz,cv.2]
        exact vf
      rw [okf] at q
      refine (failed h.localArea q (by rw [r.mem]; exact p.fixed)).weaken fun u w =>
        .inr ⟨.inr ⟨load,vf⟩,w.1,?_⟩
      exact p.frame.trans ((by rw [← r.mem]; exact w.2 : Frame (stable s) x.ram u.ram).mono
        fun _ hq => .inl hq)
  · rw [rowCostG,ite_eq_right bad,ite_eq_right load]
    have nd : phType x.ram (phAt i) ≠ 2 := by rw [ty]; exact fun e => bad (.inl e)
    have ni : phType x.ram (phAt i) ≠ 3 := by rw [ty]; exact fun e => bad (.inr e)
    have nostop : ¬ rowStops src m i := by
      rintro (b | ⟨l,_⟩)
      · exact bad b
      · exact load l
    refine (skipRow c hi small nd ni (by rw [ty]; exact load)).weaken fun y q => .inl ⟨nostop,
      q.1,by rw [q.2]; exact p.fixed,by rw [accG,ite_eq_right load,q.2]; exact values,
      by rw [accG,ite_eq_right load]; exact bounds.skip,?_,by rw [q.2]; exact p.frame⟩
    intro k hk
    by_cases lt : k < i
    · exact p.good k lt
    · have : k = i := by omega
      rw [this]
      exact nostop

end Kernel.Proofs.Direct.ProcRecovery.Scan
