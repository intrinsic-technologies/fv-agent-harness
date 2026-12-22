import Kernel.Proofs.PrepParamsTokens
import Kernel.Proofs.PrepParamsSeed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure AtHex (l : Loader) (e : PlatformEnv) (x y : View) : Prop where
  ip : y.pc = 0x20b010
  active : Active l x y
  epoch : y.regs[12] = e.bootEpochSec.toBitVec
  digits : Bytes y.ram y.regs[14] (e.bootSeed.data.toList.flatMap pair)
  idx : y.regs[0] = 0

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {a : Addr}

theorem hex_start (s : Cursor l x 0x20affb a (seedCmdToken e).data.toList y)
    (epoch : y.regs[12] = e.bootEpochSec.toBitVec) :
    PrepCert.Cert w l 4 y (AtHex l e x) := by
  have b := s.active
  have bytes := (Probe.seed_hit b.held.code s.bytes).2
  apply PrepCert.Cert.atPc s.ip
  prep_step ip20affb with [s.src]
  prep_step ip20afff
  prep_step ip20b001
  prep_step ip20b003
  apply PrepCert.Cert.done
  exact ⟨rfl,⟨b.held,by simpa using b.sp,by simpa using b.bp,by simpa using b.dst,
    by simpa using b.other⟩,by simpa using epoch,by simpa using bytes,by simp⟩

theorem SeedInput.run (s : SeedInput l e x y) (size : e.bootSeed.size = 32) :
    PrepCert.Cert w l (seedCost + 4) y (AtHex l e x) := by
  obtain ⟨a,c⟩ := s.cmd
  exact (seed_match c size).bind fun _ t => hex_start t.1 (t.2.trans s.epoch)

theorem toHex (w : InitialWorld) (l : Loader) (e : PlatformEnv) :
    ∃ n, ∀ x, Entry w l e x → PrepCert.Cert w l n x (AtHex l e x) := by
  by_cases input : Command e l.command.data.toList ∧ e.bootSeed.size = 32
  · obtain ⟨n,parse⟩ := input.1.run input.2 w l
    refine ⟨lengthCost l + (6 + (11 + (n + (seedCost + 4)))),?_⟩
    intro x h
    refine (kstrnlen h).bind ?_
    intro y len
    refine (call_parser h len).bind ?_
    intro z args
    refine (parser_entry h args).bind ?_
    intro t first
    exact (parse first).bind fun _ s => s.run h.seed
  · exact ⟨0,fun _ h => False.elim (input ⟨command h.valid,h.seed⟩)⟩

end Kernel.Proofs.Direct.PrepParams
