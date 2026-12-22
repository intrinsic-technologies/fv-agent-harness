import Kernel.Proofs.World

noncomputable section

namespace Kernel.Proofs.Premise
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Elf Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def program : ByteArray := ⟨#[
  0x7f,0x45,0x4c,0x46,2,1,1,0, 0,0,0,0,0,0,0,0,
  2,0,62,0,1,0,0,0, 0,0,0,0,1,0,0,0,
  64,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,64,0,56,0, 1,0,0,0,0,0,0,0,
  1,0,0,0,5,0,0,0, 120,0,0,0,0,0,0,0,
  0,0,0,0,1,0,0,0, 0,0,0,0,0,0,0,0,
  2,0,0,0,0,0,0,0, 2,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0, 0xeb,0xfe]⟩

private theorem valid_program : ValidUserElf program := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, ?_, 0, by decide, by decide⟩
  intro i hi
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  decide

def world : InitialWorld where
  layout := c6iMetalLayout
  netCfg := testDestination.filter
  elfService := program
  elfTools := program
  elfController := program
  inodes := bootRamfsInodes c6iMetalLayout 1
  payload := fun id => if id = 3 then ⟨#[65]⟩ else ByteArray.empty

theorem valid_world : world.ValidFor c6iMetalLayout testDestination.filter := by
  refine ⟨?_, rfl, rfl, 1, by decide, rfl⟩
  refine ⟨c6iMetalLayout_valid, rfl, by decide, valid_program, valid_program, valid_program,
    by decide, by decide, by decide, by decide, ?_⟩
  unfold PhysRange.disjoint
  decide

theorem nonempty_key : 0 < (world.payload 3).size := by decide

end Kernel.Proofs.Premise
