import Kernel.Proofs.UserAccessStable

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.maxSteps 420

variable {i : Fin 16} {m : Ram} {ip p : Addr}

theorem rootZero (h : Tables m i) (path : Mapped m (c6iMetalLayout.slotPml4 i) ip p) :
    (ix ip 39).val = 0 := by
  obtain ⟨x,_,_,hx,cx,_⟩ := path.levels
  by_cases high : (ix ip 39).val = 256
  · have e := hx.1.unique (h.highRoot high).1
    rw [e] at cx
    exact absurd cx (by unfold Link; decide)
  apply Classical.byContradiction
  intro low
  have hole : WordAt m (cell i 0 (ix ip 39)) 0 := by
    simpa [UserState.header,initialWord,nextPage,low,high] using h.tree.head (p := 0) (by decide) (ix ip 39)
  have e := hx.1.unique (rootRead ip hole).1
  rw [e] at cx
  exact absurd cx (by unfold Link; decide)

theorem canonicalRoot (low : (ix ip 39).val = 0) (valid : canonical48 ip = true) :
    ip.toNat < 2^39 := by
  rw [ix_eq] at low
  have sign : ip.extractLsb' 47 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,BitVec.reduceToNat]
    omega
  simp only [canonical48,sign,beq_self_eq_true,↓reduceIte,beq_iff_eq] at valid
  have top := congrArg BitVec.toNat valid
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,BitVec.reduceToNat] at top
  omega

variable [inst : Bindings] {s : BusCpu} {b : BitVec 8} {n : Nat}

theorem Stages.canonical (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    {phys : Address_Translation} (st : Stages s n ip (.ok (b,phys))) : canonical48 ip = true := by
  cases st with
  | @fetched l a _ _ create lin _ _ =>
    have next := createLogicalAddress_run (afterFetches s n) (nullDataSegment s.CS) ip 8 (by decide)
    have eq : l = (logicalAddressFromOracle (afterFetches s n).oracle
        (nullDataSegment s.CS) s.CPL ip).1 :=
      Except.ok.inj (congrArg Prod.fst (create.symm.trans next))
    subst l
    have t := variantAttempt h (.self i s) (n+1)
    have seg := nullSegment s.CS cs.code cs.data (by rw [cs.stack]; rfl) ip
    have val := linear t.machine h.flat
      (logicalAddressFromOracle (afterFetches s n).oracle (nullDataSegment s.CS) s.CPL ip).1
      ip seg (by change (0 : Int) < 1; decide) .Normal_Alignment true
    have la := congrArg Prod.fst (lin.symm.trans val)
    change Except.ok a = linearResult _ ip .Normal_Alignment at la
    unfold linearResult at la
    split at la
    · contradiction
    split at la
    · rename_i endCheck
      unfold endpoints at endCheck
      cases hc : canonical48 ip
      · rw [hc] at endCheck
        contradiction
      · rfl
    · split at la <;> contradiction

theorem fetch8_low (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (n : Nat) (ip : Addr) (byte : BitVec 8)
    (read : ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok byte) :
    ip.toNat < 2^46 := by
  obtain ⟨p,st⟩ := stageOfFetch h cs holes backed read
  obtain ⟨l,hu,addr,size,phys,_⟩ := successfulByte h cs st
  have hw := variantAttempt h (.self i s) (n+1)
  have tabs : Tables s.external.ram i := ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
  cases tabs.route ip with
  | miss path =>
    have fail := UserAccess.absent hw.machine hu .Memory_Execute
      (by rw [hw.root,addr]; exact path _ hw.frame)
    rw [singleError hw.machine.cr0 (by omega) (by omega) fail] at phys
    cases phys
  | deny path =>
    obtain ⟨a,d,r⟩ := path _ hw.frame
    rw [← hw.root,← addr] at r
    have fail := kernel hw.machine hu .Memory_Execute r
    rw [singleError hw.machine.cr0 (by omega) (by omega) fail] at phys
    cases phys
  | hit _ _ path =>
    have low := rootZero tabs (path _ (Frame.refl _))
    exact Nat.lt_trans (canonicalRoot low (st.canonical h cs)) (by decide)

end Kernel.Proofs.Direct.UserAccess
