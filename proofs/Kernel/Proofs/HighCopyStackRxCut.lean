import Kernel.Proofs.HighCopyStackRxWindow
import Kernel.Proofs.PlanHistory
import Kernel.Proofs.HighCopyStackSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf Kernel.Spec.PageTable
open Direct.HighCopy (packet_at rxAt)
open Direct.RunService (source Held Packet History)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {pkt : RxCompletion} {va cap : Addr} {m : Ram} {P : History} {x y : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {art : KernelArtifact}
variable {boot b c : PlatformState} {j k u n : Nat} {R : Resume.Post}

abbrev RxCheck (pkt : RxCompletion) (va cap : Addr) (m : Ram) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) :=
  Secure (RxWindow pkt cap) (RxJournal pkt va cap m) w e sig

structure RxAt (pkt : RxCompletion) (va cap : Addr) (m : Ram) (b : PlatformState) : Prop where
  pc : b.cpu.RIP = lm.rxCopyEntryPc
  sp : regRsp b.cpu = 0x123fec8
  proc : regRdi b.cpu = Transport.proc lm 0
  dest : regRsi b.cpu = va
  src : regRdx b.cpu = source pkt
  count : regRcx b.cpu = rxCount pkt cap
  tables : Frame (c6iMetalLayout.slotTables 0).contains m b.cpu.external
  tree : UserState.Tree b.cpu.external 0
  held : Frame (Held pkt) m b.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.atCall (entry : RxEntry pkt va cap x y) (tree : UserState.Tree x.ram 0)
    (held : Frame (Held pkt) x.ram b.cpu.external)
    (same : Direct.HighCert.Matches (RxWindow pkt cap) y (view b)) :
    RxAt pkt va cap x.ram b := by
  have regs : b.cpu.GPR = y.regs := same.regs
  refine ⟨same.pc.trans entry.request.pc,?_,?_,?_,?_,?_,?_,?_,held⟩
  · change b.cpu.GPR[4] = _
    rw [regs]; exact entry.request.sp
  · change b.cpu.GPR[7] = _
    rw [regs]; exact entry.request.procArg
  · change b.cpu.GPR[6] = _
    rw [regs]; exact entry.request.start
  · change b.cpu.GPR[2] = _
    rw [regs]; exact entry.src
  · change b.cpu.GPR[1] = _
    rw [regs]; exact entry.request.size
  · refine (entry.frame.mono ?_).trans (same.direct.mem.mono ?_)
    · intro p hp
      have := UserState.slot_tables hp
      unfold Window
      omega
    · intro p hp
      have h : BootPT.area p := by
        have := UserState.slot_tables hp
        unfold BootPT.area
        omega
      grind [Direct.Inputs]
  · apply (tree.frame entry.request.frame).frame
    refine same.direct.mem.mono ?_
    intro p hp
    have h := UserState.pages_area _ p hp
    grind [Direct.Inputs]

omit [Kernel.Proofs.NetworkConfig] in
theorem RxAt.journal (atCall : RxAt pkt va cap m b) (tree : UserState.Tree m 0)
    (packet : Packet P m pkt) {p : Addr} {v : UInt8}
    (log : RxJournal pkt va cap m p v) : rxAt b p v := by
  unfold rxAt
  rw [atCall.dest,atCall.src,atCall.count]
  obtain ⟨i,hi,hp,get⟩ := log
  have hit := Nat.lt_of_lt_of_le hi (rxFit pkt cap)
  refine ⟨i,hi,?_,(atCall.held _ (.inr (packet.buffer hit))).trans get⟩
  have walk : walkUserVa b.cpu.external (c6iMetalLayout.slotPml4 0) (va.toNat+i) =
      walkUserVa m (c6iMetalLayout.slotPml4 0) (va.toNat+i) :=
    tree.holds.walk_frame atCall.tables _ _ _ _
  unfold userByteAddress at hp ⊢
  rw [walk]
  exact hp

theorem RxAt.transport (atCall : RxAt pkt va cap m b) (tree : UserState.Tree m 0)
    (packet : Packet P m pkt) (atK : traceWith e sig boot k = b)
    (req : Transport.request lm art (traceWith e sig boot) j k 35)
    (dest : va = regRdi (traceWith e sig boot j).cpu)
    (size : cap = regRsi (traceWith e sig boot j).cpu)
    (path : Resume.PlanCost e sig (RxCheck pkt va cap m w e sig) n k b R)
    (popped : ∀ {i a}, R i a → (view a).regs[4] = 0x123fed0) :
    Transport.receiveCopy lm art (traceWith e sig boot) k
      (fun i => storesAt e (steppedWith e sig boot i)) (CoveredPrefix e sig boot) := by
  subst b
  refine Direct.HighCopy.receive_plan (R := R) req atCall.proc (atCall.dest.trans dest)
    ?_ ?_ atCall.tree.holds ?_ ?_
  · rw [atCall.count,rxCount_nat,← size]
    exact Nat.min_le_right _ _
  · rw [atCall.src,atCall.count]
    exact Nat.le_trans (Nat.add_le_add_left (rxFit pkt cap) _) packet.range.2.2
  · apply path.toPrefix.map
    intro i a z o _ step
    exact ⟨step.trace.rx.1,step.trace.rx.2.mono fun _ _ => atCall.journal tree packet⟩
  · intro i a post
    rw [atCall.sp]
    change _ < (view a).regs[4].toNat
    rw [popped post]
    decide

theorem rx_span (span : Span e sig (RxCheck pkt va cap m w e sig)
    k (traceWith e sig boot k) u c) (start : CoveredPrefix e sig boot k)
    (req : Transport.request lm art (traceWith e sig boot) j k 35) :
    Transport.request lm art (traceWith e sig boot) j u 35 ∧
    ∀ i, k ≤ i → i < u → Transport.ioStores lm art (traceWith e sig boot) i
      (storesAt e (steppedWith e sig boot i)) :=
  Secure.receive_span span start req

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
