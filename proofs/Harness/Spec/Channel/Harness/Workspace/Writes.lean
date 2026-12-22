import Harness.Spec.Channel.Harness.Workspace.Prefix

set_option autoImplicit false
namespace JobChannel.Harness.Workspace

theorem get_position (t : Table) (who : Owner) (fd pos : Nat) :
    (t.position who fd pos).get who fd = (t.get who fd).map (fun h => {h with pos}) := by
  unfold Table.position Table.get
  cases he : t.slots who fd <;> simp [he, put]

end JobChannel.Harness.Workspace
