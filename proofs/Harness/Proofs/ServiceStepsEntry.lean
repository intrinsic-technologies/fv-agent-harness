import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging
open Secure
open Pipes (Tape)
variable {s t a b : CPU} {r : KernelRun} {k i j n l u v : Nat}
    {log : Tape} {env : Environment Mem} {p : Code.Port}
    {e : Secure.Event Mem} {es : List (Secure.Event Mem)}
open Kernel.Spec.Elf Kernel.Spec.PageTable
open Launch.Machine (srcAddr dstAddr srcEnd sizeAddr Inputs)

private theorem readData (m : Ram) (a : BitVec 64) (n : Nat) :
    (ramReadBytes m a n).data =
      ((List.range' 0 n).map fun i => ramReadByte m (a + BitVec.ofNat 64 i)).toArray := by
  let get := fun i : Nat => ramReadByte m (a + BitVec.ofNat 64 i)
  have loop (is : List Nat) (b : ByteArray) :
      (Id.run (forIn is b fun i t => pure (.yield (t.push (get i))))).data =
        b.data ++ (is.map get).toArray := by
    induction is generalizing b with
    | nil => simp
    | cons i is ih =>
      rw [List.forIn_cons]
      simpa [ByteArray.data_push] using ih (b.push (get i))
  unfold ramReadBytes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, bind_pure]
  have data := loop (List.range' 0 n) (ByteArray.emptyWithCapacity n)
  rw [show (ByteArray.emptyWithCapacity n).data = #[] from rfl, Array.empty_append] at data
  simpa [get] using data

private theorem readLength (m : Ram) (a : BitVec 64) (n : Nat) :
    (ramReadBytes m a n).size = n := by
  change (ramReadBytes m a n).data.size = n
  simp [readData]

private theorem readAt (m : Ram) (x : Word) (lt : i < n) :
    baByte (ramReadBytes m x n) i = ramReadByte m (bump x i) := by
  rw [baByte,dite_eq_left (by rw [readLength]; exact lt)]
  simp [ByteArray.getElem_eq_getElem_data,readData,bump]

theorem Backed.range {x : Word} (h : Backed s.external.ram) (ok : Area x n)
    (start : endText ≤ x.toNat) : WritableRange s x n := by
  have limit : x.toNat + n ≤ 0x104000000 := ok.limit
  exact ⟨start,by omega,fun i lt => (h.perms (ok.part (by omega))).2⟩

theorem Backed.lower {x : Word} (h : Backed s.external.ram)
    (high : 0x103ef1000 + 8*n ≤ x.toNat) (top : x.toNat ≤ 0x103ff0000) : Lower s x n := by
  have f : floor = 0x100300000 := rfl
  induction n generalizing x with
  | zero => rw [Lower]; omega
  | succ n ih =>
    have eq : (x-8).toNat = x.toNat - 8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ x.toNat; omega)
    have area : Area (x-8) 8 := .inr (by omega)
    have rw := h.perms area
    exact ⟨by omega,rw.2,rw.1,ih (by omega) (by omega)⟩

def PrivateAt (r : KernelRun) (k : Nat) (m : Ram) :=
  ∀ i < 4096, PhysicalMemory.read m (bump privatePage.base i) =
    PhysicalMemory.read (r.state k).cpu.external (bump privatePage.base i)

theorem PrivateAt.inputs (h : PrivateAt r k s.external.ram) (live : Backed s.external.ram) :
    Inputs s (pageOf r k) := by
  have source : Area srcAddr 4096 := by unfold Area; decide
  refine ⟨readLength ..,⟨fun i lt => (live.perms (source.part (by omega))).1,?_⟩,
    live.range source (by decide),live.range (by unfold Area; decide) (by decide),
    (live.perms (by unfold Area; decide)).1,(live.perms (by unfold Area; decide)).2⟩
  intro i hi
  have eq := inSlot s.external source hi
  rw [phys_start,h i hi] at eq
  rw [pageOf,readAt _ _ hi,ramReadByte]
  let x := bump srcAddr i
  change (0#8 ||| BitVec.ofNat 8 (memByte s.external (x+0)).toNat <<< (0:Nat)) = _
  rw [show x+0 = x by simp,memByte,eq,BitVec.shiftLeft_zero,BitVec.zero_or]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (UInt8.toNat_lt _))

structure Installed (r : KernelRun) (k : Nat) (s : CPU) : Prop where
  image : r.world.elfService = ServiceElf.image
  text : Text s.external.ram
  live : Backed s.external.ram
  page : PrivateAt r k s.external.ram
  ready : ReadyToStep s
  start : s.RIP = pcAt 0
  rsp : Area (stackPtr s) 8
  room : srcEnd + 2408 ≤ (Code.aligned s).toNat
  top : (Code.aligned s).toNat ≤ 0x103ff0000

theorem Installed.entry (h : Installed r k s) : Entry r k s := by
  have high := h.room
  exact ⟨h.image,⟨h.text.mapped,h.ready,by change 0x100100000 ≤ 0x104000000; decide,h.start⟩,
    (h.live.perms h.rsp).1,h.live.lower (by change srcEnd + _ ≤ _; omega) h.top,
    by omega,h.page.inputs h.live⟩

end JobChannel.HTTPS.Agent.ServiceElf.Slot
