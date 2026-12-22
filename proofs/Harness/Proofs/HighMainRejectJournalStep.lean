import Harness.Proofs.HighMainRejectWalk
import Harness.Proofs.ProcessServiceCallsAdvance

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

theorem stepAtJournal : JournalStep :=
  journalStep ServiceTrace.advance

theorem walkAtJournal : JournalWalk :=
  journalWalk stepAtJournal

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
