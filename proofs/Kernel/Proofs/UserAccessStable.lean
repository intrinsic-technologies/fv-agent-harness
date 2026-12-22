import Kernel.Proofs.UserAccessFetch

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 500

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {b : BitVec 8} {n : Nat}

theorem stageOfFetch (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (ok : ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok b) :
    ∃ p, Stages s n ip (.ok (b,p)) := by
  change ((Mem_Fetch ip ((8 : Nat) : Int)).run (afterFetches s n)).1 = .ok b at ok
  have v := UserInstr.Prefix.Variant.self i s
  by_cases over : 15 < (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat
  · rw [fetchGuard (afterFetches s n) ip 8 (by decide) over] at ok
    cases ok
  have fit : (BitVec.add (BitVec.sub ip s.RIP) (BitVec.ofNat 64 (8/8))).toNat ≤ 15 :=
    Nat.le_of_not_gt over
  obtain ⟨bytes,p,good | ⟨j,e,lt,good,fail⟩⟩ := fetchPrefix h cs holes backed n ip 1
  · rw [fetchOK h v 8 (by decide) fit good] at ok
    have eq : bytes 0 = b := by
      simpa [immPartial, X86.Runtime.setSlice] using ok
    subst b
    have first := good 0 (by decide) s v
    refine ⟨p 0,?_⟩
    simpa using (show Stages s (n + 0) (ip + BitVec.ofNat 64 0) (.ok (bytes 0,p 0)) from first)
  · rw [fetchError h v 8 (by decide) fit lt good fail] at ok
    cases ok

theorem successfulByte (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    {p : Address_Translation} (st : Stages s n ip (.ok (b,p))) :
    ∃ l, User l ∧ l.linear_address = ip ∧ l.num_bytes = 1 ∧
      (Translate_Linear_To_Physical.interpreted l .Memory_Execute).run (afterFetches s (n+1)) =
        (.ok p,afterFetches s (n+1)) ∧
      (Physical_Mem_Fetch p).run (afterFetches s (n+1)) = (.ok b,afterFetches s (n+1)) := by
  cases st with
  | @fetched l a _ _ create lin phys byte =>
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
    · obtain rfl := Except.ok.inj la
      refine ⟨_,⟨?_,rfl⟩,rfl,rfl,phys,byte⟩
      unfold Is_User_Mode_Access
      rw [show (linearize (logicalAddressFromOracle (afterFetches s n).oracle
        (nullDataSegment s.CS) s.CPL ip).1 ip).translation_cpl = 3 from h.cpl]
      rfl
    · split at la <;> contradiction

theorem fixedByte (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i) (ip : Addr) :
    ∃ x : BitVec 8, ∀ n b, ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok b → b = x := by
  have tabs : Tables s.external.ram i := ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
  have info (n : Nat) (b : BitVec 8)
      (ok : ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok b) :
      ∃ p l, User l ∧ l.linear_address = ip ∧ l.num_bytes = 1 ∧
        (Translate_Linear_To_Physical.interpreted l .Memory_Execute).run (afterFetches s (n+1)) =
          (.ok p,afterFetches s (n+1)) ∧
        (Physical_Mem_Fetch p).run (afterFetches s (n+1)) = (.ok b,afterFetches s (n+1)) := by
    obtain ⟨p,st⟩ := stageOfFetch h cs holes backed ok
    exact Exists.intro p (successfulByte h cs st)
  cases tabs.route ip with
  | miss path =>
    refine ⟨0,?_⟩
    intro n b ok
    obtain ⟨p,l,hu,addr,size,phys,_⟩ := info n b ok
    have hw := variantAttempt h (.self i s) (n+1)
    have fail := UserAccess.absent hw.machine hu .Memory_Execute
      (by rw [hw.root,addr]; exact path _ hw.frame)
    rw [singleError hw.machine.cr0 (by omega) (by omega) fail] at phys
    cases phys
  | deny path =>
    refine ⟨0,?_⟩
    intro n b ok
    obtain ⟨p,l,hu,addr,size,phys,_⟩ := info n b ok
    have hw := variantAttempt h (.self i s) (n+1)
    obtain ⟨a,d,r⟩ := path _ hw.frame
    rw [← hw.root,← addr] at r
    have fail := kernel hw.machine hu .Memory_Execute r
    rw [singleError hw.machine.cr0 (by omega) (by omega) fail] at phys
    cases phys
  | hit q page path =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (backed q page.start)
    refine ⟨x.toBitVec,?_⟩
    intro n b ok
    obtain ⟨p,l,hu,addr,size,phys,byte⟩ := info n b ok
    have hw := variantAttempt h (.self i s) (n+1)
    have tr := mapped hw.machine hu .Memory_Execute
      (by rw [hw.root,addr]; exact path _ hw.frame) page.ram
    have ht := Walk.single hw.machine.cr0 (by omega) (by omega) tr
    obtain rfl := Except.ok.inj (congrArg Prod.fst (phys.symm.trans ht))
    have hp : UserState.Reads i q := .inl page.start
    have hb : PhysicalMemory.read (afterFetches s (n+1)).external q = some x :=
      (bus_byte _ _ hp.off_uart).trans hx
    have physRead := Walk.fetch (afterFetches s (n+1)) (hw.machine.env.smrr _)
      (singleTranslation l (userWB l q)) hb
    exact Except.ok.inj (congrArg Prod.fst (byte.symm.trans physRead))

theorem fetch8_stable (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (n l : Nat) (ip : Addr) (byte byte' : BitVec 8)
    (hn : ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok byte)
    (hl : ((Mem_Fetch ip 8).run (afterFetches s l)).1 = .ok byte') : byte = byte' := by
  obtain ⟨_,same⟩ := fixedByte h cs holes backed ip
  exact (same n byte hn).trans (same l byte' hl).symm

end Kernel.Proofs.Direct.UserAccess
