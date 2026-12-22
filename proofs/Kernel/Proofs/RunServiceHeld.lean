import Kernel.Proofs.RunServiceHeldBytes
import Kernel.Proofs.RunServiceTargets

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h r k : Nat} {live : List RxCompletion} {c : RxCompletion} {P : History}
  {d : Ena.Device} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {t : BusCpu}

theorem Ring.entry_miss (inv : Ring P h live d m) (used : c ∈ live)
    (dma : cfg.dma = c6iMetalLayout.nicDma) {cause : DmaCause} {out : Option IoQueue}
    {arrived : Prop} {p : Addr} (src : RxPost.Origin cfg d arrived out cause p) :
    ¬ Entry c.producer p := by
  cases src with
  | scratch pub short | payload pub short _ =>
    exact outside_buffers (RxPost.Buffer.of_offset pub.posted.1 short rfl dma)
  | @completion _ _ rank off _ short adv _ =>
    obtain ⟨q,_,hq,_,low,_,high⟩ := adv
    obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
    obtain ⟨start,stop⟩ := inv.ranks.bounds used
    change h + live.length ≤ rank at low
    change rank < h + 32 at high
    intro hit
    apply distinct (r := rank) (by omega) (by omega) hit
    have base : cfg.dmaBase = 0x1600000 := by rw [Config.dmaBase,dma]; rfl
    unfold Entry cqBase
    rw [base,addr_nat (by omega)]
    omega

theorem Ring.async_frame (inv : Ring P h live d m) (used : c ∈ live)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (f : Option ByteArray) (i : Ena.Input) :
    Frame (Held c) m (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i).ram := by
  intro p hp
  rcases hp with entry | buf
  · let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i
    change peek u.ram p = _
    rw [← u.replayed]
    apply RunIngress.replay_miss
    intro w hw eq
    exact inv.entry_miss used dma (RxPost.origin (cfg := cfg) (d := d)
      (m := m) (frame := f) (i := i) (inv.programmed.targets dma) hw) (eq.symm ▸ entry)
  · have free := inv.no_reuse (List.mem_append.mpr (.inl used))
    exact RxPost.unposted_frame (inv.programmed.targets dma) dma (by rw [free]; decide) m f i p buf

theorem Ring.finish_frame (inv : Ring P h live s.nic s.ram) (used : c ∈ live)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) :
    Frame (Held c) s.ram (finishRx s i).ram := by
  simp only [finishRx]
  split
  · rename_i pending q _ hq
    split
    · obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
      rw [cq_ram dma _ _ rfl rfl]
      apply (cq_outside s.ram (h + live.length) pending).mono
      intro p hp
      rcases hp with entry | buf
      · obtain ⟨lo,hi⟩ := inv.ranks.bounds used
        have bound := inv.room
        rw [List.length_append] at bound
        exact distinct hi (by omega) entry
      · exact outside_buffers buf
    · exact .refl _
  · exact .refl _

theorem Owned.frame (start : Owned P h live r (handled cfg d m)) (used : c ∈ live)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (safe : IoSafe cfg d m i) :
    let io := applyBar0Writes cfg d m i
    Frame (Held c) (handled cfg d m).ram (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).ram := by
  let u := serviceControl (handled cfg d m) i
  have ctl : Stable (handled cfg d m) u := (Stable.refl _).control dma i safe.control
  have pre : Owned P h live r u := start.stable ctl
  have pending := Ring.finish_frame (s := u) pre.ring used dma i
  have rest := (Stable.refl (finishRx u i)).repair.transmit dma i safe.tx
  obtain ⟨tail,after⟩ := start.io dma i safe
  have rx := after.ring.async_frame (List.mem_append.mpr (.inl used)) dma f i
  exact ((ctl.mem.mono (fun _ hp => Held.region hp)).trans pending).trans
    ((rest.mem.mono (fun _ hp => Held.region hp)).trans rx)

theorem Running.hold (a : Running e sig b k h live x) (used : c ∈ live)
    (t : BusCpu) (mem : Frame RxRegion x.cpu.external t.external.ram)
    (events : Ordinary (barEvents x.nic.cfg t.external.ram))
    (programmed : Programmed x.nic.cfg (handled x.nic.cfg x.nic.dev t.external.ram).nic
      (handled x.nic.cfg x.nic.dev t.external.ram).ram) :
    Frame (Held c) x.cpu.external (complete e (raiseSignal (sig k) x) t).1.cpu.external := by
  have trigger := ordinary x.nic.dev events
  have start := a.ordinaryOwned mem events
  have device := start.frame used a.dma (e.nicInput k) (e.rxFrames k) (start.safe _ programmed)
  dsimp only [complete]
  rw [(raised_fields _ _).1,(raised_fields _ _).2.2.1,a.index]
  exact ((mem.trans trigger.mem).mono (fun _ hp => Held.region hp)).trans device

end Kernel.Proofs.Direct.RunService
