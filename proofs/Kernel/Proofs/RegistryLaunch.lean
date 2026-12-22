import Kernel.Proofs.RegistryHistory
import Kernel.Proofs.RegistryGdt
import Kernel.Proofs.Read
import Kernel.Spec.Guarantees.StartPage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable Direct Direct.EntryRestore.Rep
open Direct.Schedule.UserReturn
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def keyBytes (p : Addr) : Prop := privatePage.contains p ∨ bootScratch.contains p

structure KeyPages (w : InitialWorld) (online : Bool) (m : Ram) : Prop where
  page : ramReadBytes m privatePage.base 4096 = startPage w.deviceMac online
  stage : ramReadBytes m bootScratch.base bootScratch.size = Elf.littleEndianBytes 0 4096

structure Launch (state : TraceStates) (k : Nat) : Prop where
  first : Kernel.Proofs.Checked.FirstUser state k
  zero : Resume.SlotZero k (state k)
  topology : Transport.initialTopology FsRun.lm state k
  mapped : serviceStartPageMapped (state k)
  confined : ∀ i, userMappingsConfined (state k) i
  memory : UserRun.UserMemory (state k).cpu.external
  service : ServiceInput (state k).cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c : PlatformState} {k : Nat} {m n : Ram} {q : Addr}
  {x y z : View} {ip sp fl ret : Addr} {s : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem key_fixed (hw : valid w) (hq : keyBytes q) : nicFixed w q := by
  rcases hq with page | stage
  · exact slot_fixed hw (.inr ⟨0,UserRun.private_slot page⟩)
  · have low : Wipe.boot.area q := by
      change 0x803000 ≤ q.toNat ∧ q.toNat < 0x804000 at stage
      rw [Wipe.boot_area]
      omega
    refine ⟨Wipe.stable low hw,(Wipe.separated low hw).2.1,?_,?_⟩
    all_goals rw [Wipe.boot_area] at low; unfold Window; omega

theorem KeyPages.wipe (exit : Wipe.Exit w e .boot a c)
    (image : ramReadBytes a.cpu.external privatePage.base 4096 =
      startPage w.deviceMac online) :
    KeyPages w online c.cpu.external := by
  have f := exit.keepOther (j' := .page) (by intro h; cases h)
  refine ⟨(f.read_slice _ _ ?_).trans image,exit.bootStage⟩
  exact fun _ hi => LoaderSpan.member (a := privatePage.base) (n := 4096) (by decide) hi

omit [Kernel.Proofs.NetworkConfig] in
theorem KeyPages.frame (h : KeyPages w online m) (f : Frame keyBytes m n) : KeyPages w online n :=
  ⟨(f.read_slice _ _ fun _ hi => .inl
      (LoaderSpan.member (a := privatePage.base) (n := 4096) (by decide) hi)).trans h.page,
   (f.read_slice _ _ fun _ hi => .inr
      (LoaderSpan.member (a := bootScratch.base) (n := 4096) (by decide) hi)).trans h.stage⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem KeyPages.stable (h : KeyPages w online m) (hw : valid w)
    (f : Frame (Resume.StableByte w) m n) : KeyPages w online n :=
  h.frame (f.mono fun _ hp => (key_fixed hw hp).1)

omit [Kernel.Proofs.NetworkConfig] in
theorem key_bounds (hq : keyBytes q) :
    (0x803000 ≤ q.toNat ∧ q.toNat < 0x804000) ∨ 47*2^30 ≤ q.toNat := by
  rcases hq with page | stage
  · exact .inr (UserState.slot_high (UserRun.private_slot page)).1
  · exact .inl stage

theorem KeyPages.iret (h : KeyPages w online a.cpu.external) (ready : SlotModel.Ready w e a)
    (step : BusStep e a (leave (input e a) ip sp fl)) :
    KeyPages w online (complete e a (leave (input e a) ip sp fl)).1.cpu.external :=
  h.frame (device_frame_on step.retire step.ram ready.dma ready.bar
    fun _ hp => (key_fixed ready.world hp).2.1)

theorem ServiceInput.launch (h : ServiceInput a.cpu.external)
    (ready : SlotModel.Ready w e a) (he : EnvValid c6iMetalLayout e)
    (state : traceWith e sig b k = a) (clear : ¬ Resume.Pending (raiseSignal (sig k) a))
    (pc : a.cpu.RIP = 0x2071c6) (atRet : AtReturn (input e a) ip sp fl)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad a.cpu.external 0x20d1f0 32 = 0)
    (pre : Console.PreUser (traceWith e sig b) k) :
    Launch (traceWith e sig b) (k+1) ∧
    Frame Descriptors.Area a.cpu.external (traceWith e sig b (k+1)).cpu.external ∧
    (∀ online, KeyPages w online a.cpu.external →
      KeyPages w online (traceWith e sig b (k+1)).cpu.external) := by
  have mem := (raised_fields (sig k) a).2.2.2.2.1
  have fields := (raised_fields (sig k) a).2.2.2.2.2
  have loaded : ServiceInput (raiseSignal (sig k) a).cpu.external := by rw [mem]; exact h
  obtain ⟨step,user,cr3,cur,post,pres,nmi⟩ := loaded.iret (ready.raise _) he clear
    (fields.1.trans pc) (raised_return ready atRet _) (fields.2.2.1.trans root)
    (by rw [mem]; exact current)
  have edge : Edge e sig k a _ _ := step.retire
  have covered : CoveredPrefix e sig b k := fun j hj gap => pre j hj (gap_at_user gap)
  have next := (edge.actual state covered).2.1
  rw [← next] at user cr3 cur post pres nmi
  have first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) (k+1) :=
    ⟨user,pre.succ (by rw [state]; exact ready.core.priv)⟩
  have topo := post.files.pipes.topology first post.files.roles.fields post.files.roles.free.state
    cr3 cur post.page (post.memory.toSlotMemory.tree 0).holds
  refine ⟨⟨first,⟨user,topo.1.2.1⟩,topo,topo.2.1,fun i =>
    (post.memory.toSlotMemory.tree i).holds.confined,post.memory.memory pres nmi,post⟩,
    Gdt.iret ready state step,?_⟩
  intro online pages
  rw [next]
  rw [← mem] at pages
  exact pages.iret (ready.raise _) step

end Kernel.Proofs.Registry
