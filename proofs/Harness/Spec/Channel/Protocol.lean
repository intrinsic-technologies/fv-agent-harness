import Std

/-! `JobChannel` is the namespace of the harness model: the three programs, the pipes between
them and the HTTPS connection to the provider. The name stands for the channels of one job. A
job is one boot of the machine with one task and one conversation. -/

set_option autoImplicit false
namespace JobChannel

abbrev Bytes := List UInt8

def requestMax : Nat := 2097152
def replyMax : Nat := 1048576

def fits (bound size : Nat) : Prop := 0 < size ∧ size ≤ bound
instance (bound size : Nat) : Decidable (fits bound size) := by unfold fits; infer_instance

end JobChannel
