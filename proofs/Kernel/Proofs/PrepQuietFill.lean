import Kernel.Proofs.PrepQuietLow
import Kernel.Proofs.PrepQuietErase
import Kernel.Proofs.PrepCopyHigh

namespace Kernel.Proofs.Direct.PrepQuiet.Clear
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem highSite : PrepCert.Site 0x206f00 byteHigh :=
  ⟨PrepCert.Form.storeHigh8X_ok _ _ _ (by unfold RexPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.storeHigh8X_local _ _ _,
    Fill.ip206f00.bytes,by decide,⟨4,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

variable {w : InitialWorld} {l : Loader} {x : View} {s ret dst p : Addr} {n : Nat}

theorem run (h : Caller w l s ret dst p n x) :
    PrepCert.Cert w l (Fill.cost n) x (Post s ret dst p n x) := by
  by_cases eq : dst = p
  · subst dst
    exact runLow h
  apply run_with_store h
  intro i y hi loop
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have high := (h.area (by omega)).resolve_left (fun low => eq low.1)
  obtain ⟨guard,eff⟩ := loop.high hi high.1 high.2
  refine .issue highSite pc guard fun a => ?_
  rw [eff]
  exact ⟨by change inText 0x206f04; unfold inText; decide,h.byte_permit hi,.done rfl⟩

end Kernel.Proofs.Direct.PrepQuiet.Clear
