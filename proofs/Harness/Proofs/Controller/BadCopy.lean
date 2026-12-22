import Harness.Proofs.Controller.BadSymbol

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

variable [StackModel σ]

theorem badByte (p : Writer img origin k d.length i s) (f : parseCode.found img)
    (lt : i < d.length) (src : ByteSource s (gpr s 9) d)
    (bad : idChar d[i] ≠ true) (flag : octet origin 15 = 0) : BadRow img s := by
  have active := p.active
  rw [copyPC,ite_eq_right (Nat.ne_of_lt lt)] at active
  obtain ⟨a,pa,ea⟩ := at756 (active.start f) (by rw [p.index,sourceIndex]; exact src.read i lt)
  rw [p.index,sourceIndex,resident8 src.data i lt] at ea
  have val : gpr a 2 = d[i].toBitVec.setWidth 64 := by rw [ea]; rfl
  obtain ⟨t,pt,kt⟩ := rejectChar pa.toSite val bad
  have stable := ((Quiet.refl s).write ea).then kt.quiet
  have flow := active.read (p := locals) (pa.join pt) (stable 4 (by decide)) (stable 5 (by decide))
  have live : octet t 8 = 1 := by rw [octet,kt 8 (by decide),ea]; exact p.live lt
  have no : octet t 15 = 0 := by rw [octet,stable 15 (by decide),p.stable 15 (by decide)]; exact flag
  exact (symbolExit flow.atEnd f live no).before flow

variable [Separate σ]

theorem badPrefix {i : Nat} {s : X86.State σ} (p : Writer img origin k d.length i s)
    (f : parseCode.found img) (limit : d.length ≤ 64) (klt : k < 4096)
    (suf : Suffix s pos size (d ++ rest)) (ptr : gpr origin 9 = bump replyAddr pos)
    (hit : j < d.length) (bad : idChar d[j] ≠ true) (le : i ≤ j)
    (flag : octet origin 15 = 0) : BadRow img s := by
  have lt : i < d.length := by omega
  have src : ByteSource s (gpr s 9) d := by
    rw [p.stable 9 (by decide),ptr]; exact suf.prefix p.active.space
  by_cases valid : idChar d[i] = true
  case neg => exact badByte p f lt src valid flag
  have later : i < j := Nat.lt_of_le_of_ne le (by intro e; subst j; exact bad valid)
  obtain ⟨t,step,post⟩ := copyByte p f lt limit klt src valid
  have below := keyOrder (i := k+1) (j := 4096) klt
  rw [keyNext] at below
  have delta := Patch.addName (k := k) step.ch
    (by rw [candidateOffset,idNat klt (by omega)]; omega)
    (by rw [candidateOffset,idNat klt (by omega)]; omega)
  have flow := Flow.mk post.active (.parser step.encoded) delta
  exact (badPrefix post f limit klt (suf.move delta (nameSafe _)) ptr hit bad later flag).before flow
termination_by j-i
decreasing_by omega

theorem badCopy (p : Active img s 0x6fe) (f : parseCode.found img)
    (args : IdArgs s size cnt idx pos d.length tag) (l : IdLocals s cnt calls k d.length)
    (fit : JobChannel.fits idMax d.length) (klt : k < 4096) (pending : idx < cnt)
    (suf : Suffix s pos size (d ++ rest)) (bad : d.all idChar ≠ true) : BadRow img s := by
  have existsBad : ∃ j, ∃ lt : j < d.length, idChar d[j] ≠ true := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply List.all_eq_true.mpr
    intro ch mem
    obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem mem
    exact Classical.byContradiction fun h => no ⟨j,lt,h⟩
  obtain ⟨j,lt,err⟩ := existsBad
  obtain ⟨a,pa,start⟩ := beginCopy p f args.len l fit
  have path := p.read (p := locals) pa (start.stable 4 (by decide)) (start.stable 5 (by decide))
  exact (badPrefix start f fit.2 klt (suf.move path.patch localSafe) args.ptr
    lt err (Nat.zero_le _) (args.pending pending)).before path

end Parsing

end JobChannel.Controller
