import Kernel.Proofs.FlowCertTransportEarlyPipeRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.enter
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.save_reader
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.save_writer
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.boot_allocate
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.prepare
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.reader
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.writer
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FsRun.Journal.Create.pipe_create
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.directory
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.create_entry
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Journal.pipe_exit
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.connect
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.boot_pipes
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.service_lookup
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.private_call
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.to_console
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.after_roles
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.console_kept
end Kernel.Proofs.Direct.NetRun.Early
