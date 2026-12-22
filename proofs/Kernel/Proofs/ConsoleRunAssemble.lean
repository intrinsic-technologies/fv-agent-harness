import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunTail
import Kernel.Proofs.ConsoleRunProgress
import Kernel.Proofs.ConsoleRunController

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b a c : PlatformState} {i j k n count : Nat} {hv up : Bool}
  {x y : View} {mac : MacAddr} {m : Ram}

structure Rendered (mac : MacAddr) (hv up : Bool) (count : Nat) (x y : View) : Prop where
  built : Tx.Built (text Kernel.Proofs.selectedDestination mac hv up count) y
  piece : Piece 16 (firstText Kernel.Proofs.selectedDestination mac hv up ++ lastText Kernel.Proofs.selectedDestination up count) x.ram y.ram

theorem rendered (h : Piece 16 (firstText Kernel.Proofs.selectedDestination mac hv up) x.ram y.ram)
    (buf : Tx.Buffer 0 banner x.ram) {z : View} (tail : Tail up count y z) :
    Rendered mac hv up count x z := by
  have part := h.append tail.piece (by rw [firstLength])
  refine ⟨⟨tail.pc,tail.stack.sp,tail.stack.bp,?_,part.extend buf rfl,?_⟩,part⟩
  · rw [textLength]
    exact tail.lens
  · rw [textLength]
    omega

theorem built_after (h : Rendered mac hv up count x y) (mt : Matches y (view c))
    (hw : valid w) (fr : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    Tx.Built (text Kernel.Proofs.selectedDestination mac hv up count) (view c) := by
  have r := h.built
  refine ⟨mt.pc.trans r.pc,?_,?_,?_,r.buf.frame hw (fr.mono fun _ hp => hp.1.1),r.size⟩
  · rw [mt.regs,r.sp]
  · rw [mt.regs,r.bp]
  · rw [mt.regs]
    exact r.lens

def KeptAfter (w : InitialWorld) (p : Addr) : Prop := Preserved w p ∧ ¬ UartMemory p

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldsKept (hw : valid w) (p : Addr) (hp : NicFields p) : KeptAfter w p := by
  refine ⟨fieldsStable hw p hp,?_⟩
  change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
  unfold NicFields Window at hp
  omega

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  restored : Restored (view b).regs (view c)
  frame : Frame (KeptAfter w) b.cpu.external c.cpu.external

theorem startCursor (pos : Position w e sig b₀ i b) (pc : (view b).pc = 0x20a130)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (atCount : count = (ramReadU16 b.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat)
    (bound : count ≤ 11) (hyper : Hypervisor e hv) (empty : Writes (obsWith e sig b₀) i = []) :
    Cursor Kernel.Proofs.selectedDestination w e (traceWith e sig b₀) (obsWith e sig b₀) i i
      (bootReport Kernel.Proofs.selectedDestination w.deviceMac hv up count)
      (setupLog ++ Tx.writes (text Kernel.Proofs.selectedDestination w.deviceMac hv up count)) := by
  rw [← exactReport]
  apply Cursor.start _ empty
  apply status.toStatus.anchor _ _ _ bound hyper
  · rw [pos.atIndex]
    exact pc
  · rw [pos.atIndex]
    exact pos.ready.cpu.core.priv
  · rw [pos.atIndex]
    exact atCount

theorem Queried.transmit (q : Queried w e sig b₀ hv i b j a)
    (he : EnvValid c6iMetalLayout e)
    (cur : Cursor Kernel.Proofs.selectedDestination w e (traceWith e sig b₀) (obsWith e sig b₀) i i
      (bootReport Kernel.Proofs.selectedDestination w.deviceMac hv up count)
      (setupLog ++ Tx.writes (text Kernel.Proofs.selectedDestination w.deviceMac hv up count)))
    (cert : NicExec.GuardCert n (view a) (Rendered w.deviceMac hv up count (view a))) :
    Resume.Plan e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) j a (Returned w e sig b₀ b) := by
  have start := q.pos.build (dest := Kernel.Proofs.selectedDestination) he cert
    (fun _ post => post.piece.protectedFrame.mono Protected.bus)
  apply start.plan.bind
  intro k c out
  obtain ⟨y,hy,mt,fr⟩ := out.final
  have hw := q.pos.ready.cpu.world
  have built := built_after hy mt hw fr
  have saved := (hy.piece.saved q.saved).retained hw (fr.mono fun _ hp => hp.1.1)
  have cursor := (cur.through q.le q.silent).through out.le out.silent
  have path := suffixPlan he out.pos built saved cursor
  apply (path.map (Q := Check Kernel.Proofs.selectedDestination w e sig b₀) (fun _ _ _ _ _ h => Or.inl h)).weaken
  rintro l d ⟨final,restored,keep⟩
  refine ⟨final,restored,?_⟩
  have before : Frame (Preserved w) b.cpu.external c.cpu.external :=
    q.frame.trans ((hy.piece.protectedFrame.mono (fun _ hp => hp.2)).trans
      (fr.mono fun _ hp => hp.1))
  exact (before.mono fun _ hp => hp.1).trans
    (keep.mono fun p hp => ⟨Preserved.outside p hp.1,hp.2⟩)

end Kernel.Proofs.Direct.Console.Report
