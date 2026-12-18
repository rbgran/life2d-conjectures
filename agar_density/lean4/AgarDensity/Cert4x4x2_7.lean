import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_7 : ByteArray := buildReachChunk 7

theorem reach_chunk_7 : checkReachChunk 7 bs44_7 = true := by
  native_decide

theorem score_chunk_7 : checkScoreChunk 7 bs44_7 = true := by
  native_decide

end AgarDensity
