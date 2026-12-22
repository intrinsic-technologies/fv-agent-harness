import Kernel.Proofs.PortCodecParseStore

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.GrubBoot
open HexLoop
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem prefixCert (w : InitialWorld) (l : Loader) (e : PlatformEnv)
    (i : Nat) (hi : i ≤ 32) :
    ∃ n, ∀ {x : View} {a : Addr}, HexInput e a x → PrepCert.Cert w l n x (Head e a x i) := by
  induction i with
  | zero =>
    exact ⟨0,fun h => .done ⟨h.pc,Cursor.start h⟩⟩
  | succ i ih =>
    obtain ⟨n,prev⟩ := ih (Nat.le_of_succ_le hi)
    exact ⟨n + (pairCost (baByte e.bootSeed i) + 10),
      fun h => (prev h).bind fun _ s => parseByte h hi s⟩

theorem hexLoop_uniform (w : InitialWorld) (l : Loader) (e : PlatformEnv) :
    ∃ n, ∀ {x : View} {a : Addr}, HexInput e a x → PrepCert.Cert w l n x (HexPost e x) := by
  obtain ⟨n,body⟩ := prefixCert w l e 32 (Nat.le_refl _)
  refine ⟨n+1,?_⟩
  intro x a h
  refine (body h).bind fun y s => ?_
  have ip : y.pc = 0x20b095 := s.pc
  exact PrepCert.Cert.jmp8 ip20b095 0x20b0a2 (by decide +kernel) (by unfold inText; decide) ip
    (.done ⟨rfl,s.cursor.keep,s.cursor.writes,s.cursor.seed⟩)

end Kernel.Proofs.Direct.PrepParams
