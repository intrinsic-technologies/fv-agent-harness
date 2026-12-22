import Kernel.Proofs.NicBarRetire
import Kernel.Proofs.DmaCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {a b c : PlatformState} {o : StepObs} {pc next base : Addr} {r : BitVec 5}
  {off : Nat} {v : BitVec 32} {m : Ram}

structure Standby (b : PlatformState) : Prop where
  dev : b.nic.dev = {} ∨ b.nic.dev = DmaCold.device
  armed : Service.Armed b.nic.cfg b.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Standby.cold (h : Service.Cold w b) : Standby b :=
  ⟨.inl h.idle,h.image.armed⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Standby.reset (h : DmaCold.Ready b) : Standby b :=
  ⟨.inr h.dev,h.poll⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Standby.raise (h : Standby b) (s : Option AsyncSignal) : Standby (raiseSignal s b) := by
  rcases s with _ | (_ | _) <;> exact ⟨h.dev,h.armed⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Standby.idle {t : BusCpu} (h : Standby b)
    (cpu : Frame (Service.PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    Service.Idle b t.external.ram (complete e b t) := by
  rcases h.dev with cold | reset
  · exact Service.idle_armed cold h.armed cpu
  · have ready : DmaCold.Ready b := ⟨reset,by rw [reset]; exact DmaCold.armed_iff.mpr h.armed⟩
    exact DmaCold.idle ready cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem Standby.step (h : Standby b) (edge : Edge e sig i b c o)
    (ret : retiredMemory e (raiseSignal (sig i) b) = some m)
    (cpu : Frame (Service.PollByte b.nic.cfg) b.cpu.external m) :
    c.nic = b.nic ∧ c.cpu.external = m ∧ Standby c ∧ c.rxCursor = b.rxCursor := by
  obtain ⟨t,ht,rfl,rfl⟩ := retired_iff.mp edge
  have eq := Option.some.inj (ret.symm.trans ht.ram)
  subst m
  have f := raised_fields (sig i) b
  have idle := (h.raise (sig i)).idle (t := t) (e := e) (by rw [f.1,f.2.2.2.2.1]; exact cpu)
  have same := idle.nic.trans f.1
  refine ⟨same,idle.ram,?_,idle.cursor.trans f.2.2.2.1⟩
  constructor
  · rw [same]; exact h.dev
  · rw [same,idle.ram]; exact h.armed.frame cpu

def OutsideIST (p : Addr) := ¬ NmiFrameBytes awsInterruptProfile p

omit [Kernel.Proofs.NetworkConfig] in
theorem barOutside (cfg : Ena.Config) (p : Addr) (hp : cfg.bar0Range.contains p) :
    OutsideIST p := by
  have lo := hp.1
  change cfg.mmioBase.toNat ≤ p.toNat at lo
  rw [Service.bar_base] at lo
  change 0xa8000000 ≤ p.toNat at lo
  unfold OutsideIST
  rw [InterruptFrame.inside]
  omega

theorem Standby.pauses (h : Standby b) (path : Span e sig (Interruption w e sig) i b j c) :
    c.nic = b.nic ∧ Frame OutsideIST b.cpu.external c.cpu.external ∧
      Standby c ∧ c.rxCursor = b.rxCursor := by
  refine path.fold (fun _ x => x.nic = b.nic ∧ Frame OutsideIST b.cpu.external x.cpu.external ∧
    Standby x ∧ x.rxCursor = b.rxCursor) ⟨rfl,.refl _,h,rfl⟩ ?_
  rintro k x y obs ⟨nic,fr,idle,cursor⟩ edge irq
  obtain ⟨t,ht,ret⟩ := irq.retired
  have poll := ret.mono (fun p hp => barOutside x.nic.cfg p (Service.poll_bar _ _ hp))
  obtain ⟨same,ram,post,rx⟩ := idle.step edge ht.ram poll
  exact ⟨same.trans nic,by rw [ram]; exact fr.trans ret,post,rx.trans cursor⟩

def ConfigWord (off : Nat) : Prop :=
  off + 4 ≤ barSize ∧ ∀ k ∈ Service.pollWords, off + 4 ≤ k ∨ k + 4 ≤ off

omit [Kernel.Proofs.NetworkConfig] in
theorem ConfigWord.frame (cfg : Ena.Config) (m : Ram) (v : BitVec 32) (h : ConfigWord off) :
    Frame (Service.PollByte cfg) m (store m off v) := by
  rintro _ ⟨k,hk,i,hi,rfl⟩
  have bound : ∀ x ∈ Service.pollWords, x + 4 ≤ barSize := by decide
  exact store_away cfg m v h.1 (bound _ hk) (h.2 _ hk) i hi

theorem Result.config (h : Result w e sig next off (.imm v) i b j c) (start : Standby b)
    (word : ConfigWord off) :
    c.nic = b.nic ∧ Frame OutsideIST (store b.cpu.external off v) c.cpu.external ∧
      Standby c ∧ c.rxCursor = b.rxCursor := by
  obtain ⟨k,a,o,_,path,_,_,edge,ret⟩ := h.last
  obtain ⟨nic,fr,idle,cursor⟩ := start.pauses path
  obtain ⟨same,ram,post,rx⟩ := idle.step edge ret.ram (word.frame _ _ v)
  exact ⟨same.trans nic,by rw [ram]; exact fr.storeBoth (ptr off) v,post,rx.trans cursor⟩

structure Programmed (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (next : Addr) (m : Ram) (_j : Nat) (c : PlatformState) : Prop where
  ready : Ready w e c
  standby : Standby c
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  nic : c.nic = b.nic
  cursor : c.rxCursor = b.rxCursor
  frame : Frame OutsideIST m c.cpu.external

end Kernel.Proofs.Direct.NicBar
