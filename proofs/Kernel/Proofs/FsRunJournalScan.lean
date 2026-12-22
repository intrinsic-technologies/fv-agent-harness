import Kernel.Proofs.FsRunJournalRule

namespace Kernel.Proofs.Direct.FsRun.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

fs_journal count_step
fs_journal Count.entry
fs_journal Count.finish
fs_journal Count.accumulate
fs_journal Count.space
fs_journal Count.cycle
fs_journal Count.scan
fs_journal Count.run
fs_journal Count.boot
fs_journal Create.probe
fs_journal Create.miss
fs_journal Create.skip_busy
fs_journal Create.pipe_found
fs_journal Create.boot_pipe_found
fs_journal Create.check_file
fs_journal Create.past_file
fs_journal Create.seek_file
fs_journal Create.boot_seek
fs_journal Create.restore
fs_journal Create.finish

end Kernel.Proofs.Direct.FsRun.Journal
