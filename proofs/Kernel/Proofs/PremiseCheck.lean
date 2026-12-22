import Kernel.Proofs.ConfiguredCheck
import Kernel.Spec.Guarantees.PremiseChecks
import Kernel.Proofs.PremiseLoader
import Kernel.Proofs.PremiseStart

namespace Kernel.Proofs.PremiseCheck
open Kernel.Spec.Guarantees

open Kernel.Spec.Guarantees.Definitions

theorem configuredPremises (d : Destination) : PremisesInhabited (configured d) := by
  let mac : Kernel.Spec.PacketFilter.MacAddr := ⟨2,0,0,3,0,1⟩
  obtain ⟨b, hb⟩ := Premise.model_boot d mac
  have l := Premise.loader_valid (Premise.cpu_present d)
  exact ⟨⟨Premise.networkWorld d mac, Premise.env, b, hb⟩,
    Premise.networkWorld d mac, Premise.env, Premise.loader, Premise.cpu d,
    Premise.valid_networkWorld d mac, Premise.valid_env, Premise.linear d,
    ⟨l.mbiHeader, l.memoryMap, l.commandLine, l.modules, l.spanLayout⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Premise.nonempty_key⟩

end Kernel.Proofs.PremiseCheck

namespace Kernel.Statements
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

theorem fullGuaranteePremisesInhabited :
    ∀ d, Permitted d → PremisesInhabited (configured d) :=
  fun d _ => Kernel.Proofs.PremiseCheck.configuredPremises d

end Kernel.Statements

namespace Kernel.Proofs.Internal
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PinnedKernel

theorem pinnedBootPremises : PremisesInhabited pinnedKernel := by
  have h := Kernel.Statements.fullGuaranteePremisesInhabited testDestination Configured.testPermitted
  rw [Configured.pinned] at h
  exact h

end Kernel.Proofs.Internal
