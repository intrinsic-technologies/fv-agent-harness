import Kernel.Proofs.IngressRunTimedStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open RunService (Reading Held)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {D : Addr → Prop} {pc : Addr} {ps : List Addr} {v : View} {Q : View → Prop}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {boot start a c d : PlatformState}
  {i rank : Nat} {pkt : RxCompletion} {live : List RxCompletion} {o r : StepObs}
  {cfg : FilterConfig} {f : ByteArray}

structure Cursor (cfg : FilterConfig) (f : ByteArray) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (boot start : PlatformState) (rank : Nat) (pkt : RxCompletion)
    (live : List RxCompletion) (ps : List Addr) (i : Nat) (a : PlatformState) : Prop where
  ready : SlotModel.HighCert.Ready w e a
  state : SlotModel.KernelState a
  kept : SlotModel.Kept start a
  data : SlotModel.DataKept start a
  inv : Reading e sig boot rank pkt live i a
  held : Frame (Held pkt) start.cpu.external a.cpu.external
  suffix : ∃ v, Leaf (RxPost.Buffer pkt.id) ps v (Exit cfg f (view start)) ∧
    v.ram = start.cpu.external ∧ HighCert.Matches (RxPost.Buffer pkt.id) v (view a) ∧
    Frame (Resume.StableByte w) v.ram a.cpu.external

timed_rule Cursor.beginCall
timed_rule Cursor.resume

namespace Cursor

theorem erase (h : Cursor cfg f w e sig boot start rank pkt live ps i a) :
    IngressFilter.Cursor cfg f w e sig boot start rank pkt live ps i a := by
  obtain ⟨v,code,ram,mt,fr⟩ := h.suffix
  exact ⟨h.ready,h.state,h.kept,h.data,h.inv,h.held,v,code.erase,ram,mt,fr⟩

theorem advance (h : Cursor cfg f w e sig boot start rank pkt live (pc :: ps) i a)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) a)) :
    ∃ c o, CheckedCall pkt w e sig i a c o ∧
      Cursor cfg f w e sig boot start rank pkt live ps (i+1) c ∧ Booked pc (raiseSignal (sig i) a) c ∧
      ∃ t, BusStep e (raiseSignal (sig i) a) t ∧ RunIngress.FilterStep (raiseSignal (sig i) a) t := by
  obtain ⟨v,code,ram,mt,fr⟩ := h.suffix
  obtain ⟨op,origin,stamp,pub,ip,g,nw,cont⟩ := code.uncons w
  obtain ⟨c,o,wit,ready,_,keep,_⟩ :=
    SlotModel.HighCert.ordinary h.ready h.state.segments clear origin ip mt g
  obtain ⟨⟨inv,held⟩,rel,frame⟩ := wit.result (packetPolicy (boot := boot) (rank := rank)
    (pkt := pkt) (live := live) (m := start.cpu.external)) ⟨h.inv,h.held⟩ fr
  obtain ⟨t,issued,_⟩ := wit.bus
  exact ⟨c,o,.issue wit (fun _ _ bad => False.elim bad) pub,
    ⟨ready,wit.kernel h.state,h.kept.trans keep,h.data.trans wit.data,inv,held,_,
      cont (reading e sig op i a),by simp only [Effect.apply,nw,Write.ram]; exact ram,rel,frame⟩,stamp.witness wit,t,issued.uniform.1,
    .read issued.raw (h.ready.raise (sig i)).core.priv (nw _)⟩

end Cursor
end Kernel.Proofs.Direct.IngressFilter.Timed
