import Kernel.Proofs.ProcRecoveryMagic
import Kernel.Proofs.KernelTables.ImageElf

namespace Kernel.Proofs.Direct.ProcRecovery.Magic
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem checkElfMagicPrefix : Pair 0x205f7e 0x629580 0x205f8b 0x7f := by
  have cmp : Site 0x205f7e (cmpByte (.rip 0x4235fb) 0x7f) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f85 (Form.jcc32 5 0x20d) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629580 1 by direct_bounds)

theorem checkElfMagicE : Pair 0x205f8b 0x629581 0x205f98 0x45 := by
  have cmp : Site 0x205f8b (cmpByte (.rip 0x4235ef) 0x45) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f92 (Form.jcc32 5 0x200) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629581 1 by direct_bounds)

theorem checkElfMagicL : Pair 0x205f98 0x629582 0x205fa5 0x4c := by
  have cmp : Site 0x205f98 (cmpByte (.rip 0x4235e3) 0x4c) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f9f (Form.jcc32 5 0x1f3) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629582 1 by direct_bounds)

theorem checkElfMagicF : Pair 0x205fa5 0x629583 0x205fb2 0x46 := by
  have cmp : Site 0x205fa5 (cmpByte (.rip 0x4235d7) 0x46) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fac (Form.jcc32 5 0x1e6) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629583 1 by direct_bounds)

theorem checkElfClass64 : Pair 0x205fb2 0x629584 0x205fbf 0x2 := by
  have cmp : Site 0x205fb2 (cmpByte (.rip 0x4235cb) 0x2) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fb9 (Form.jcc32 5 0x1d9) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629584 1 by direct_bounds)

theorem checkElfLittleEndian : Pair 0x205fbf 0x629585 0x205fcc 0x1 := by
  have cmp : Site 0x205fbf (cmpByte (.rip 0x4235bf) 0x1) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fc6 (Form.jcc32 5 0x1cc) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629585 1 by direct_bounds)

structure Post (dst : Addr) (ok : Bool) (x y : View) : Prop where
  pc : y.pc = if ok then dst else 0x206198
  regs : y.regs = x.regs
  ram : y.ram = x.ram

structure Chain (pc dst : Addr) where
  valid : Ram → Bool
  cost : Ram → Nat
  run : ∀ {x : View}, x.pc = pc → Cert (cost x.ram) x (Post dst (valid x.ram) x)

def stop (dst : Addr) : Chain dst dst :=
  ⟨fun _ => true,fun _ => 0,fun ip => .done ⟨ip,rfl,rfl⟩⟩

def Pair.thenCheck {pc a next dst : Addr} {v : BitVec 8}
    (test : Pair pc a next v) (tail : Chain next dst) : Chain pc dst where
  valid m := (memLoad m a 8 == v) && tail.valid m
  cost m := if memLoad m a 8 = v then 2 + tail.cost m else 2
  run := by
    intro x ip
    by_cases e : memLoad x.ram a 8 = v
    · rw [ite_eq_left e,beq_iff_eq.mpr e,Bool.true_and]
      refine (test.run ip).bind ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_left e] at p
      have t := tail.run p
      rw [m] at t
      exact t.weaken fun _ z => ⟨z.pc,z.regs.trans r,z.ram.trans m⟩
    · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e,Bool.false_and]
      refine (test.run ip).weaken ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_right e] at p
      exact ⟨p,r,m⟩

def checks : Chain 0x205f7e 0x205fcc :=
  checkElfMagicPrefix.thenCheck (checkElfMagicE.thenCheck (checkElfMagicL.thenCheck (checkElfMagicF.thenCheck
    (checkElfClass64.thenCheck (checkElfLittleEndian.thenCheck (stop 0x205fcc))))))

def Valid (m : Ram) : Prop :=
  memLoad m 0x629580 8 = 0x7f ∧ memLoad m 0x629581 8 = 0x45 ∧
  memLoad m 0x629582 8 = 0x4c ∧ memLoad m 0x629583 8 = 0x46 ∧
  memLoad m 0x629584 8 = 2 ∧ memLoad m 0x629585 8 = 1

theorem valid_iff (m : Ram) : checks.valid m = true ↔ Valid m := by
  simp [checks,Pair.thenCheck,stop,Valid]

theorem steps (m : Ram) (valid : Valid m) : checks.cost m = 12 := by
  obtain ⟨a,b,c,d,e,f⟩ := valid
  simp only [checks,Pair.thenCheck,stop,a,b,c,d,e,f,↓reduceIte]

theorem run {x : View} (ip : x.pc = 0x205f7e) :
    Cert (checks.cost x.ram) x (Post 0x205fcc (checks.valid x.ram) x) := checks.run ip

theorem accepted {x : View} (ip : x.pc = 0x205f7e) (valid : EhdrMagicValid x.ram) :
    Cert 12 x (Post 0x205fcc true x) := by
  obtain ⟨a,b,c,d,e,f,_⟩ := valid
  have v : Valid x.ram := ⟨a,b,c,d,e,f⟩
  have cert := run ip
  rw [(valid_iff _).mpr v,steps _ v] at cert
  exact cert

end Kernel.Proofs.Direct.ProcRecovery.Magic
