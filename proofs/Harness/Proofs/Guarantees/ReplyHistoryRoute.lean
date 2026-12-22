import Harness.Proofs.Guarantees.ReplyHistoryBoot
import Harness.Proofs.Guarantees.ReplyHistoryBlocks
import Harness.Proofs.Guarantees.ReplyHistoryComposition
import Harness.Proofs.Guarantees.OnlineHistoryDriver

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable
open ServiceObservable.OnlineHistory (SentQuiet TakenQuiet GateAtCuts PhysicalRun StartAtCuts)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def FailedRead : Prop :=
  ∀ pre : List Bytes, Http.Cpu.AllBlocksUsed (pre ++ [[]]) →
    Http.response (pre ++ [[]]) = [] ∧ Http.response pre = []

variable {check : RoomCheck} {r : KernelRun} {k n i : Nat} {h : History.State}

theorem turn (reads : HighMain.ReadJournal) (gate : GateAtCuts)
    (post : PhysicalRun) (sent : SentQuiet) (taken : TakenQuiet) (failed : FailedRead)
    (caller : Caller check) (run : HighMain.Run r k (k+n)) (lt : i < n)
    (header : HeaderAt r k n i h) : Turn check r k n (HeaderAt r k n) i h := by
  obtain ⟨root,s,loop,⟨z,link,rest⟩,supply,loaded,rfl,head,empty⟩ := header
  rcases reads run link.bound link.toBoundary head empty with ⟨quiet,cut⟩ |
      ⟨j,v,ij,hi,visit,stable,q,body,here,bytes,status,quiet,unchanged,request⟩
  · rw [Nat.add_sub_cancel_left] at cut
    obtain ⟨out,eq,piece⟩ := cut
    exact .unavailable (quiet.same (Nat.le_of_lt lt)) eq piece
  have before := quiet.same (Nat.le_of_lt ij)
  rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with eq | active
  · subst j
    exact .pending ⟨[],(List.append_nil _).trans before.symm⟩ unchanged
  have live : HttpRoute.Ready r k n j v :=
    ⟨z,OnlineHistory.resume link hi visit,stable.rest rest⟩
  rcases gate run active live supply body here bytes status with ⟨last,out,eq,piece⟩ |
      ⟨m,origin,a,jm,mn,ready,posting,admitted,_,held,entry,same⟩
  · rw [unchanged] at eq
    exact .unavailable (last.trans before) eq piece
  have prior := same.trans unchanged
  rw [before] at entry
  have key : ∃ key, Main.bootKey r k = some key := by
    have ok := posting.source.valid
    cases eq : Main.bootKey r k with
    | none => rw [eq] at ok; contradiction
    | some key => exact ⟨key,rfl⟩
  obtain ⟨key,enabled⟩ := key
  have keyed := posting
  rw [enabled] at keyed
  obtain ⟨l,x,ml,ln,posts,tick,wire,_,outcome⟩ := post run enabled keyed ready entry
  obtain ⟨socket,atPost,resting⟩ := ready
  have user := atPost.user
  rcases outcome with ⟨endAt,calls⟩ | ⟨y,u,raw,later,calls,after,back,parsed⟩
  · subst l
    have silence := (pipes sent taken run user ml ln calls).1
    exact .pending ⟨[x],posts.symm⟩ (silence.trans prior)
  have both := pipes sent taken run user ml ln (.ofLive calls)
  have tried : Tried r k i l loop.history q x :=
    ⟨admitted,wire,both.2.trans (held.trans request),posts⟩
  have index : x.tick-k = m := by omega
  exact caller (loop := loop) (s := a) (q := q) (x := x) (l := l) (i := i) run supply loaded (by omega) (by omega)
    tried (by rw [index]; exact prior) (both.1.trans prior) (by rw [index]; exact ⟨socket,atPost,resting⟩)
    posting after back (parsed.outcome failed)

theorem stages (runs : Runs) (start : StartAtCuts) (reads : HighMain.ReadJournal)
    (gate : GateAtCuts) (post : PhysicalRun) (sent : SentQuiet) (taken : TakenQuiet)
    (failed : FailedRead) (caller : Caller check) : Stages check := by
  intro run ed pin k n first cov lib
  have live := runs pin first cov lib
  refine ⟨HeaderAt run k n,boot start sent taken live,?_⟩
  exact fun before head => turn reads gate post sent taken failed caller live before head

end Harness.Proofs.ReplyHistory
