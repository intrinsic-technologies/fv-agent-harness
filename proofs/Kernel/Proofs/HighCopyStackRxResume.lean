import Kernel.Proofs.HighCopyStackRxCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf Kernel.Spec.PageTable
open Direct.HighCopy (packet_at received)
open Direct.RunService (source Held Ends Reading Origin)
open Direct.HighCert (Backing)
open Kernel.Proofs.Direct.SlotModel.HighCopy.Rx (Repost)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {pkt : RxCompletion} {va cap : Addr} {x y z t : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {art : KernelArtifact}
variable {base boot b a c : PlatformState} {h j k u i n : Nat} {live : List RxCompletion}

def RxData (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState) (k : Nat)
    (pkt : RxCompletion) (va cap : Addr) (m : Ram) (c : PlatformState) : Prop :=
  Ends pkt → Direct.UserCopy.Access.result m true 0 va (rxCount pkt cap) = 0 →
    ∃ f : ByteArray, f.size = pkt.len ∧ Origin e sig base k pkt.producer f ∧
      ∀ i, i < min pkt.len cap.toNat → ∃ p, userByteAddress m 0 (va.toNat+i) true p ∧
        peek c.cpu.external p = some f[i]!

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.data (entry : RxEntry pkt va cap (view b) y)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (post : RxResult pkt va cap y z) (branch : Repost z t)
    (same : Direct.HighCert.Matches (RxWindow pkt cap) t (view c)) :
    RxData e sig base k pkt va cap b.cpu.external c := by
  intro whole ok
  have zero := post.result.trans
    ((Direct.UserCopy.Access.result_frame entry.request.frame true va (rxCount pkt cap)).trans ok)
  rw [← rxCount_nat]
  apply received (slot := 0) (va := va) active whole (rxFit pkt cap) _ same
  intro l hl
  obtain ⟨p,access,get⟩ := post.bytes zero l hl
  have packet := packet_at active
  have fr := entry.frame (source pkt + bump l) (by
    have lo : 0x1610000 ≤ (source pkt).toNat := packet.range.1
    have := packet.read.window l (Nat.lt_of_lt_of_le hl (rxFit pkt cap))
    unfold Window at this ⊢
    omega)
  refine ⟨p,entry.access tree access,?_⟩
  rw [branch.ram]
  exact Eq.trans get fr

def RxOutcome (pkt : RxCompletion) (va cap : Addr) (y t : View) : Prop :=
  ∃ z, RxResult pkt va cap y z ∧ Repost z t

omit [Kernel.Proofs.NetworkConfig] in
theorem rxBranch (copy : Guarded w (RxWindow pkt cap) (RxJournal pkt va cap x.ram) n y
    (RxResult pkt va cap y)) :
    Guarded w (RxWindow pkt cap) (RxJournal pkt va cap x.ram) (n+4) y
      (RxOutcome pkt va cap y) := by
  refine copy.bind ?_
  intro z post
  exact .ofDirect ((HighCopy.Rx.repost post.pc).weaken fun _ branch => ⟨z,post,branch⟩)

structure RxResume (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (k : Nat) (b : PlatformState) (va cap : Addr) (i : Nat) (c : PlatformState) : Prop
    extends RxReturn pkt va cap (view b) (view c) where
  active : Reading e sig base h pkt live i c
  held : Frame (Held pkt) b.cpu.external c.cpu.external
  backing : Backing b.cpu.external c.cpu.external
  ready : SlotModel.HighCert.Ready w e c
  state : KernelState c
  kept : Kept b c
  data : DataKept b c
  landed : RxData e sig base k pkt va cap b.cpu.external c

structure RxCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (b : PlatformState) (va cap : Addr) (u : Nat) (a : PlatformState) : Prop where
  active : Reading e sig base h pkt live u a
  held : Frame (Held pkt) b.cpu.external a.cpu.external
  backing : Backing b.cpu.external a.cpu.external
  result : SlotModel.HighCert.KernelResult (RxWindow pkt cap) w e b
    (RxEntry pkt va cap (view b)) a

theorem RxCall.atCall (call : RxCall w e sig base h pkt live b va cap u a)
    (tree : UserState.Tree b.cpu.external 0) : RxAt pkt va cap b.cpu.external a := by
  obtain ⟨_,_,_,_,y,entry,same,_⟩ := call.result
  exact entry.atCall tree call.held same

theorem RxCall.resume (call : RxCall w e sig base h pkt live b va cap u a)
    (handler : KernelHandler w e sig)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (copy : ∀ {y}, RxEntry pkt va cap (view b) y →
      Guarded w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) n y
        (RxResult pkt va cap y)) :
    Resume.PlanCost e sig (RxCheck pkt va cap b.cpu.external w e sig) (n+4) u a
      (RxResume w e sig base h pkt live k b va cap) := by
  obtain ⟨ready,state,kept,data,y,entry,same,fr⟩ := call.result
  have policy : Direct.HighCert.Policy e sig
      (SlotModel.HighCert.Trace (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) w e sig)
      (RxWindow pkt cap) (fun i c => Reading e sig base h pkt live i c ∧
        Frame (Held pkt) b.cpu.external c.cpu.external) := rxPolicy (w := w) (e := e) (sig := sig) (base := base) (h := h)
    (live := live) (va := va) (cap := cap) (packet_at active)
  apply ((rxBranch (x := view b) (copy entry)).followWith handler ready state same fr
    (.rx ready.world) (SlotModel.HighCert.policyBacking b.cpu.external policy)
    ⟨⟨call.active,call.held⟩,call.backing⟩).weaken
  rintro i c ⟨⟨⟨now,held⟩,present⟩,kernel,dat,rdy,_,keep,t,⟨z,post,branch⟩,rel,_⟩
  exact ⟨(entry.repost post branch).actual rel,now,held,present,rdy,kernel,kept.trans keep,
    data.trans dat,entry.data active tree post branch rel⟩

structure RxCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (k : Nat) (b : PlatformState) (va cap : Addr) (u : Nat) (a : PlatformState) : Prop where
  before : Span e sig (RxCheck pkt va cap b.cpu.external w e sig) k b u a
  time : k+9 ≤ u
  entry : RxAt pkt va cap b.cpu.external a
  release : ∀ {boot art j}, traceWith e sig boot k = b → CoveredPrefix e sig boot k →
    Transport.request lm art (traceWith e sig boot) j k 35 →
    va = regRdi (traceWith e sig boot j).cpu → cap = regRsi (traceWith e sig boot j).cpu →
    Transport.receiveCopy lm art (traceWith e sig boot) u
      (fun i => storesAt e (steppedWith e sig boot i)) (CoveredPrefix e sig boot)

theorem RxCall.cut (call : RxCall w e sig base h pkt live b va cap u a)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (pre : Span e sig (RxCheck pkt va cap b.cpu.external w e sig) k b u a) (time : k+9 ≤ u)
    (path : Resume.PlanCost e sig (RxCheck pkt va cap b.cpu.external w e sig) n u a
      (RxResume w e sig base h pkt live k b va cap)) :
    RxCut w e sig base h pkt live k b va cap u a := by
  have entry := call.atCall tree
  refine ⟨pre,time,entry,?_⟩
  intro boot art j atK cov req dest size
  subst b
  have atU := (pre.traced rfl cov).2.1
  have now := (rx_span pre cov req).1
  exact entry.transport tree (packet_at active) atU now dest size path (fun out => out.sp)

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
