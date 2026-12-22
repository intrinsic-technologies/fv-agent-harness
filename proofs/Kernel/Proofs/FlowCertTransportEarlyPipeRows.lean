import Kernel.Proofs.FlowCertTransportEarlyPipeRule

namespace Kernel.Proofs.Direct.NetRun.Early
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

kept_row FsRun.Journal.Create.header

kept_row FsRun.Journal.Create.reader_hit

kept_row FsRun.Journal.Create.writer_hit

kept_row RoleLoader.Journal.store_handle

kept_row RoleLoader.Journal.store_pair
end Kernel.Proofs.Direct.NetRun.Early
