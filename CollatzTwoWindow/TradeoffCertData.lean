module

public import CollatzTwoWindow.WideSlackCertData

/-!
# Pure-Kernel BSP Data for the σ-Trade-Off Covers (`σ = 10⁻³, 5·10⁻³, 10⁻²`)

Pure data module (zero theorems) supplying three 512-grid `BSPTree` covers over
`(δ, d_r) ∈ [-10⁻⁷, 0.012] × [-10⁻⁷, 1]` reusing `logTable512`:
- `tradeoffBSP_1e3`: 94 leaves (22 direct + 72 collision), target `< 9452 / 10000` at `σ = 10⁻³`
- `tradeoffBSP_5e3`: 102 leaves (28 direct + 74 collision), target `< 9463 / 10000` at `σ = 5·10⁻³`
- `tradeoffBSP_1e2`: 154 leaves (33 direct + 121 collision), target `< 9476 / 10000` at `σ = 10⁻²`
-/

@[expose] public section

namespace CollatzTwoWindow

def tradeoffBSP_1e3 : BSPTree :=
  (.splitE
    (.splitE
      (.splitE
        (.splitD
          (.splitE
            (.splitD
              (.splitE
                (.splitD
                  (.splitE
                    (.leaf true 328 319 168 135 222 349 323)
                    (.leaf true 338 309 152 126 191 331 323))
                  (.splitE
                    (.leaf true 328 319 171 137 227 351 322)
                    (.leaf true 338 309 153 127 193 332 322)))
                (.leaf true 354 294 124 108 146 306 322))
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 323 176 140 238 358 321)
                        (.leaf true 331 318 171 138 225 349 321))
                      (.splitE
                        (.leaf true 326 323 177 140 240 359 320)
                        (.leaf true 331 318 172 138 227 350 320)))
                    (.leaf true 338 310 154 127 196 334 321))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 324 179 142 243 360 320)
                        (.leaf true 331 319 173 139 229 351 320))
                      (.splitE
                        (.leaf true 326 324 181 143 247 361 319)
                        (.leaf true 331 319 173 139 230 351 319)))
                    (.leaf true 338 311 155 127 198 335 320)))
                (.leaf false 353 296 1 1 1 1 256)))
            (.leaf false 384 265 1 1 1 1 256))
          (.splitE
            (.splitD
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 325 184 145 251 363 319)
                        (.splitD
                          (.splitE
                            (.leaf true 329 321 177 141 237 355 319)
                            (.leaf true 332 318 171 138 226 349 319))
                          (.splitE
                            (.leaf true 329 321 178 142 239 356 319)
                            (.leaf true 332 318 171 137 226 350 319))))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 326 185 145 255 366 319)
                            (.leaf true 327 324 183 145 249 361 319))
                          (.splitE
                            (.leaf true 324 327 186 146 257 367 318)
                            (.leaf true 327 324 183 145 249 362 318)))
                        (.splitD
                          (.splitE
                            (.leaf true 329 321 178 142 239 356 319)
                            (.leaf true 332 319 171 137 226 350 319))
                          (.splitE
                            (.leaf true 329 321 178 142 239 356 318)
                            (.leaf true 332 319 172 138 228 351 318)))))
                    (.leaf true 338 312 156 128 200 337 319))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 327 188 147 260 368 318)
                            (.leaf true 327 324 184 145 251 362 318))
                          (.splitE
                            (.leaf true 324 327 189 148 262 369 318)
                            (.leaf true 327 324 185 146 253 363 318)))
                        (.splitD
                          (.splitE
                            (.leaf true 329 322 179 142 241 357 318)
                            (.leaf true 332 319 172 138 228 351 318))
                          (.splitE
                            (.leaf true 329 322 179 142 241 357 318)
                            (.leaf true 332 319 172 138 229 351 318))))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 327 190 149 263 369 318)
                            (.leaf true 327 325 187 147 256 364 318))
                          (.splitE
                            (.leaf true 324 327 191 149 265 370 317)
                            (.splitD
                              (.leaf true 327 325 187 147 256 365 317)
                              (.splitE
                                (.leaf true 326 326 188 148 258 366 317)
                                (.leaf true 327 324 186 147 254 363 317)))))
                        (.splitD
                          (.splitE
                            (.leaf true 329 322 180 143 243 358 318)
                            (.leaf true 332 320 173 139 230 352 318))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 329 323 182 144 247 360 317)
                                (.leaf true 330 322 178 142 239 357 317))
                              (.splitE
                                (.leaf true 329 323 182 144 247 360 317)
                                (.leaf true 330 322 178 142 240 357 317)))
                            (.leaf true 332 320 173 138 231 352 317)))))
                    (.splitD
                      (.leaf true 338 313 157 128 202 338 318)
                      (.splitE
                        (.leaf true 336 316 163 132 213 344 318)
                        (.leaf false 341 311 1 1 1 1 256)))))
                (.leaf false 353 298 1 1 1 1 256))
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.splitE
                            (.splitD
                              (.leaf true 324 328 192 150 267 371 317)
                              (.splitE
                                (.leaf true 324 328 193 150 269 372 317)
                                (.leaf true 325 327 191 149 265 369 317)))
                            (.splitD
                              (.splitE
                                (.leaf true 326 326 189 149 260 367 317)
                                (.leaf true 327 325 186 147 254 364 317))
                              (.splitE
                                (.leaf true 326 326 189 148 260 367 317)
                                (.leaf true 327 325 187 147 255 364 317))))
                          (.splitE
                            (.splitD
                              (.leaf true 324 328 193 151 268 371 317)
                              (.leaf false 324 328 1 1 1 1 256))
                            (.splitD
                              (.splitE
                                (.leaf true 326 326 190 149 262 367 317)
                                (.splitD
                                  (.leaf true 327 325 187 147 256 364 317)
                                  (.splitE
                                    (.leaf true 327 325 188 148 257 365 317)
                                    (.leaf true 328 324 186 147 254 364 317))))
                              (.leaf false 327 326 1 1 1 1 256))))
                        (.splitD
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 329 323 183 145 248 361 317)
                                (.leaf true 330 322 179 142 241 357 317))
                              (.splitE
                                (.splitD
                                  (.leaf true 329 323 183 145 248 361 317)
                                  (.splitE
                                    (.leaf true 328 324 184 146 250 362 317)
                                    (.leaf true 329 323 182 144 247 360 317)))
                                (.leaf true 330 322 180 143 243 358 317)))
                            (.splitD
                              (.leaf true 332 320 173 138 231 353 317)
                              (.leaf false 332 320 1 1 1 1 256)))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 328 324 184 145 250 362 317)
                                    (.leaf false 329 323 1 1 1 1 256))
                                  (.leaf false 329 324 1 1 1 1 256))
                                (.leaf false 330 322 1 1 1 1 256))
                              (.leaf false 329 323 1 1 1 1 256))
                            (.leaf false 332 320 1 1 1 1 256))))
                      (.splitE
                        (.leaf false 326 327 1 1 1 1 256)
                        (.leaf false 331 322 1 1 1 1 256)))
                    (.leaf false 338 314 1 1 1 1 256))
                  (.splitE
                    (.leaf false 328 325 1 1 1 1 256)
                    (.leaf false 338 315 1 1 1 1 256)))
                (.leaf false 353 299 1 1 1 1 256)))
            (.leaf false 383 268 1 1 1 1 256)))
        (.leaf false 444 206 1 1 1 1 256))
      (.leaf false 511 85 1 1 1 1 256))
    (.leaf false 511 1 1 1 1 1 256))

def tradeoffBSP_5e3 : BSPTree :=
  (.splitE
    (.splitE
      (.splitE
        (.splitD
          (.splitE
            (.splitD
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 321 178 142 238 355 323)
                        (.leaf true 331 316 172 139 224 346 323))
                      (.splitE
                        (.leaf true 326 321 180 143 242 357 322)
                        (.leaf true 331 316 173 140 226 347 322)))
                    (.leaf true 338 308 155 129 195 331 323))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 322 181 144 244 358 322)
                        (.leaf true 331 317 174 141 228 348 322))
                      (.splitE
                        (.leaf true 326 322 183 145 247 359 321)
                        (.leaf true 331 317 174 140 229 349 321)))
                    (.leaf true 338 309 156 129 197 333 322)))
                (.leaf false 353 294 1 1 1 1 256))
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 323 185 147 250 360 321)
                        (.leaf true 331 318 175 141 231 350 321))
                      (.splitE
                        (.leaf true 326 323 187 148 254 362 320)
                        (.splitD
                          (.splitE
                            (.leaf true 329 319 179 144 238 353 321)
                            (.leaf true 332 317 172 139 225 347 321))
                          (.splitE
                            (.leaf true 329 320 179 143 238 354 320)
                            (.leaf true 332 317 173 140 227 348 320)))))
                    (.leaf true 338 310 157 130 199 334 321))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.leaf true 326 324 188 149 255 363 320)
                          (.splitE
                            (.leaf true 324 325 191 150 262 366 320)
                            (.leaf true 327 323 188 149 254 361 320)))
                        (.splitD
                          (.splitE
                            (.leaf true 329 320 180 144 240 354 320)
                            (.leaf true 332 317 173 140 227 348 320))
                          (.splitE
                            (.leaf true 329 320 180 144 240 355 320)
                            (.leaf true 332 317 173 140 228 349 320))))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 325 192 151 263 367 320)
                            (.leaf true 327 323 188 149 254 362 320))
                          (.splitE
                            (.leaf true 324 326 193 152 265 368 319)
                            (.splitD
                              (.splitE
                                (.leaf true 326 324 190 150 258 363 319)
                                (.leaf true 327 322 187 149 252 360 319))
                              (.leaf true 327 323 189 150 256 362 319))))
                        (.splitD
                          (.splitE
                            (.leaf true 329 320 181 145 242 355 320)
                            (.leaf true 332 318 174 140 229 349 320))
                          (.splitE
                            (.leaf true 329 320 181 145 242 356 319)
                            (.leaf true 332 318 174 140 230 350 319)))))
                    (.leaf true 338 311 158 130 201 336 320)))
                (.leaf false 353 296 1 1 1 1 256)))
            (.leaf false 384 264 1 1 1 1 256))
          (.splitE
            (.splitD
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 326 194 152 267 368 319)
                            (.leaf true 327 323 189 150 256 363 319))
                          (.splitE
                            (.leaf true 324 326 195 153 268 369 319)
                            (.splitD
                              (.splitE
                                (.leaf true 326 324 192 152 262 365 319)
                                (.leaf true 327 323 188 149 254 362 319))
                              (.splitE
                                (.leaf true 326 324 192 152 262 365 319)
                                (.leaf true 327 323 188 149 255 362 319)))))
                        (.splitD
                          (.splitE
                            (.splitD
                              (.leaf true 329 321 181 145 242 356 319)
                              (.splitE
                                (.leaf true 329 321 183 146 246 358 319)
                                (.leaf true 330 320 180 144 240 355 319)))
                            (.leaf true 332 318 174 140 230 350 319))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 329 322 184 147 247 358 319)
                                (.leaf true 330 320 180 144 240 355 319))
                              (.splitE
                                (.leaf true 329 322 184 146 247 358 319)
                                (.leaf true 330 320 180 144 240 355 319)))
                            (.leaf true 332 318 175 141 231 351 319))))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 326 196 154 270 370 319)
                            (.splitD
                              (.splitE
                                (.leaf true 326 324 192 152 262 365 319)
                                (.leaf true 327 323 189 150 256 362 319))
                              (.splitE
                                (.leaf true 326 324 192 152 262 365 319)
                                (.splitD
                                  (.leaf true 327 323 189 150 256 362 319)
                                  (.splitE
                                    (.leaf true 327 324 190 150 258 363 319)
                                    (.leaf true 328 323 188 149 254 362 319))))))
                          (.splitE
                            (.leaf true 324 327 197 154 272 371 318)
                            (.splitD
                              (.splitE
                                (.leaf true 326 325 193 152 264 366 318)
                                (.splitD
                                  (.splitE
                                    (.leaf true 327 324 190 150 258 363 318)
                                    (.leaf true 328 323 188 149 255 362 318))
                                  (.splitE
                                    (.leaf true 327 324 190 150 258 364 318)
                                    (.leaf true 328 323 189 150 256 362 318))))
                              (.splitE
                                (.leaf true 326 325 194 153 265 367 318)
                                (.splitD
                                  (.splitE
                                    (.leaf false 327 324 1 1 1 1 256)
                                    (.leaf false 328 323 1 1 1 1 256))
                                  (.leaf false 327 323 1 1 1 1 256))))))
                        (.splitD
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 329 322 185 147 249 359 319)
                                (.leaf true 330 320 180 144 241 355 319))
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 328 322 185 147 249 360 319)
                                    (.leaf true 329 322 183 146 246 358 319))
                                  (.splitE
                                    (.leaf true 328 322 186 148 251 360 319)
                                    (.leaf true 329 322 184 146 247 358 319)))
                                (.leaf true 330 321 181 145 242 356 319)))
                            (.leaf false 332 319 1 1 1 1 256))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 328 322 186 148 251 360 318)
                                    (.leaf false 329 322 1 1 1 1 256))
                                  (.leaf false 329 322 1 1 1 1 256))
                                (.leaf false 330 321 1 1 1 1 256))
                              (.leaf false 329 321 1 1 1 1 256))
                            (.leaf false 332 319 1 1 1 1 256)))))
                    (.splitD
                      (.splitE
                        (.leaf false 336 314 1 1 1 1 256)
                        (.leaf false 341 309 1 1 1 1 256))
                      (.leaf false 338 312 1 1 1 1 256)))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf false 326 326 1 1 1 1 256)
                        (.leaf false 331 321 1 1 1 1 256))
                      (.leaf false 328 324 1 1 1 1 256))
                    (.leaf false 338 313 1 1 1 1 256)))
                (.leaf false 353 297 1 1 1 1 256))
              (.splitE
                (.splitD
                  (.splitE
                    (.leaf false 328 324 1 1 1 1 256)
                    (.leaf false 338 314 1 1 1 1 256))
                  (.leaf false 333 320 1 1 1 1 256))
                (.leaf false 353 299 1 1 1 1 256)))
            (.leaf false 383 268 1 1 1 1 256)))
        (.leaf false 443 205 1 1 1 1 256))
      (.leaf false 511 83 1 1 1 1 256))
    (.leaf false 511 1 1 1 1 1 256))

def tradeoffBSP_1e2 : BSPTree :=
  (.splitE
    (.splitE
      (.splitE
        (.splitD
          (.splitE
            (.splitD
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.leaf true 326 321 190 152 254 359 323)
                        (.leaf true 331 316 177 144 231 347 323))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 322 193 153 261 363 322)
                            (.leaf true 327 320 189 151 252 357 322))
                          (.splitE
                            (.leaf true 324 323 194 154 262 363 322)
                            (.leaf true 327 320 189 151 252 358 322)))
                        (.splitD
                          (.splitE
                            (.leaf true 329 317 181 146 238 351 322)
                            (.leaf true 332 315 174 142 226 345 322))
                          (.splitE
                            (.leaf true 329 318 182 147 240 351 322)
                            (.leaf true 332 315 175 142 227 346 322)))))
                    (.leaf true 338 308 158 131 199 332 323))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 323 195 155 264 364 322)
                            (.leaf true 327 320 190 152 254 358 322))
                          (.splitE
                            (.leaf true 324 323 196 155 266 365 322)
                            (.leaf true 327 321 190 152 254 359 322)))
                        (.splitD
                          (.splitE
                            (.leaf true 329 318 182 147 240 352 322)
                            (.leaf true 332 315 175 142 228 346 322))
                          (.splitE
                            (.leaf true 329 318 182 147 240 352 322)
                            (.leaf true 332 315 175 142 228 346 322))))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 323 197 156 267 365 321)
                            (.leaf true 327 321 191 152 256 359 321))
                          (.splitE
                            (.leaf true 324 324 199 157 270 367 321)
                            (.leaf true 327 321 191 152 256 360 321)))
                        (.splitD
                          (.splitE
                            (.leaf true 329 318 183 147 242 353 321)
                            (.leaf true 332 316 176 143 230 347 321))
                          (.splitE
                            (.leaf true 329 319 183 147 242 353 321)
                            (.leaf true 332 316 176 143 230 347 321)))))
                    (.leaf true 338 309 160 132 202 333 322)))
                (.leaf false 353 294 1 1 1 1 256))
              (.splitE
                (.splitD
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.splitE
                            (.leaf true 324 324 200 158 272 367 321)
                            (.splitD
                              (.splitE
                                (.leaf true 326 322 194 154 261 362 321)
                                (.leaf true 327 321 190 152 254 359 321))
                              (.splitE
                                (.leaf true 326 322 194 154 261 362 321)
                                (.leaf true 327 321 190 152 254 359 321))))
                          (.splitE
                            (.leaf true 324 324 201 159 274 368 321)
                            (.splitD
                              (.splitE
                                (.leaf true 326 322 194 154 262 362 321)
                                (.leaf true 327 321 190 152 254 359 321))
                              (.splitE
                                (.leaf true 326 322 195 155 263 363 321)
                                (.leaf true 327 321 191 152 256 360 321)))))
                        (.splitD
                          (.splitE
                            (.leaf true 329 319 184 148 244 354 321)
                            (.leaf true 332 316 176 142 230 348 321))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 329 320 186 149 247 356 321)
                                (.leaf true 330 318 182 146 241 353 321))
                              (.splitE
                                (.leaf true 329 320 186 149 248 356 321)
                                (.leaf true 330 318 182 146 241 353 321)))
                            (.leaf true 332 316 177 143 232 348 321))))
                      (.splitE
                        (.splitD
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 324 325 203 160 278 370 321)
                                (.leaf true 325 324 200 158 272 367 321))
                              (.splitE
                                (.leaf true 324 325 203 160 278 370 320)
                                (.leaf true 325 324 200 158 272 367 320)))
                            (.splitD
                              (.splitE
                                (.leaf true 326 322 195 155 263 363 321)
                                (.splitD
                                  (.leaf true 327 321 191 152 256 360 321)
                                  (.splitE
                                    (.leaf true 327 321 192 153 258 361 321)
                                    (.leaf true 328 321 190 152 254 359 321))))
                              (.splitE
                                (.leaf true 326 322 196 156 265 364 320)
                                (.splitD
                                  (.splitE
                                    (.leaf true 327 321 192 153 258 361 321)
                                    (.leaf true 328 321 190 152 254 359 321))
                                  (.splitE
                                    (.leaf true 327 322 193 154 259 361 320)
                                    (.leaf true 328 321 191 152 256 360 320))))))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 324 325 204 161 280 371 320)
                                (.leaf true 325 324 200 158 272 367 320))
                              (.splitE
                                (.leaf true 324 325 205 161 281 372 320)
                                (.leaf true 325 324 201 159 274 368 320)))
                            (.splitD
                              (.splitE
                                (.splitD
                                  (.leaf true 326 323 196 156 265 364 320)
                                  (.splitE
                                    (.leaf true 326 323 197 156 267 365 320)
                                    (.leaf true 326 322 195 155 263 363 320)))
                                (.splitD
                                  (.splitE
                                    (.leaf true 327 322 193 154 260 361 320)
                                    (.leaf true 328 321 191 152 256 360 320))
                                  (.splitE
                                    (.leaf true 327 322 194 154 261 362 320)
                                    (.leaf true 328 321 192 153 257 360 320))))
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 326 323 197 156 267 365 320)
                                    (.leaf true 326 322 196 156 265 364 320))
                                  (.splitE
                                    (.leaf true 326 323 197 156 267 365 320)
                                    (.leaf true 326 322 196 156 265 364 320)))
                                (.splitD
                                  (.splitE
                                    (.leaf true 327 322 194 154 261 362 320)
                                    (.leaf true 328 321 192 153 257 360 320))
                                  (.splitE
                                    (.leaf true 327 322 194 154 261 362 320)
                                    (.splitD
                                      (.leaf true 328 321 192 153 258 360 320)
                                      (.splitE
                                        (.leaf true 328 321 193 154 259 361 320)
                                        (.leaf true 328 321 192 153 257 360 320)))))))))
                        (.splitD
                          (.splitE
                            (.splitD
                              (.splitE
                                (.splitD
                                  (.leaf true 329 320 187 150 249 356 321)
                                  (.splitE
                                    (.leaf true 328 320 188 150 251 357 321)
                                    (.leaf true 329 320 186 149 247 356 321)))
                                (.leaf true 330 319 183 147 242 353 321))
                              (.splitE
                                (.splitD
                                  (.leaf true 329 320 188 150 251 357 321)
                                  (.splitE
                                    (.leaf true 328 320 189 151 252 358 320)
                                    (.leaf true 329 320 186 149 248 356 320)))
                                (.leaf true 330 319 183 147 242 353 320)))
                            (.leaf true 332 317 177 143 232 349 321))
                          (.splitE
                            (.splitD
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 328 320 189 151 252 358 320)
                                    (.leaf true 329 320 187 150 249 356 320))
                                  (.splitE
                                    (.leaf true 328 320 190 152 254 358 320)
                                    (.leaf true 329 320 187 150 249 356 320)))
                                (.splitD
                                  (.leaf true 330 319 184 148 244 354 320)
                                  (.leaf false 330 319 1 1 1 1 256)))
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 328 320 190 152 254 358 320)
                                    (.leaf true 329 320 188 150 250 357 320))
                                  (.splitE
                                    (.splitD
                                      (.leaf true 328 321 190 152 254 359 320)
                                      (.splitE
                                        (.leaf true 328 321 191 152 256 359 320)
                                        (.leaf false 328 320 1 1 1 1 256)))
                                    (.leaf false 329 320 1 1 1 1 256)))
                                (.leaf false 330 319 1 1 1 1 256)))
                            (.leaf false 332 317 1 1 1 1 256)))))
                    (.splitD
                      (.splitE
                        (.leaf false 336 312 1 1 1 1 256)
                        (.leaf false 341 307 1 1 1 1 256))
                      (.leaf false 338 310 1 1 1 1 256)))
                  (.splitE
                    (.splitD
                      (.splitE
                        (.splitD
                          (.splitE
                            (.splitD
                              (.splitE
                                (.leaf true 324 325 205 161 281 372 320)
                                (.leaf true 325 324 201 159 274 368 320))
                              (.splitE
                                (.leaf true 324 326 206 162 283 372 320)
                                (.leaf true 325 324 201 159 274 368 320)))
                            (.splitD
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 326 323 198 157 268 365 320)
                                    (.leaf true 326 322 196 156 265 364 320))
                                  (.splitE
                                    (.leaf true 326 323 198 157 268 366 320)
                                    (.splitD
                                      (.splitE
                                        (.leaf true 326 323 197 156 266 364 320)
                                        (.leaf true 327 322 196 156 265 364 320))
                                      (.splitE
                                        (.leaf true 326 323 197 156 266 364 320)
                                        (.leaf true 327 322 196 156 265 364 320)))))
                                (.splitD
                                  (.splitE
                                    (.splitD
                                      (.splitE
                                        (.leaf true 327 322 195 155 263 363 320)
                                        (.leaf true 327 322 194 154 261 362 320))
                                      (.splitE
                                        (.leaf true 327 322 195 155 263 363 320)
                                        (.leaf true 327 322 194 154 261 362 320)))
                                    (.splitD
                                      (.splitE
                                        (.leaf true 328 321 193 154 259 361 320)
                                        (.leaf true 328 321 192 153 257 360 320))
                                      (.splitE
                                        (.leaf true 328 321 193 154 259 361 320)
                                        (.leaf false 328 321 1 1 1 1 256))))
                                  (.splitE
                                    (.splitD
                                      (.splitE
                                        (.leaf true 327 322 195 155 263 363 320)
                                        (.leaf true 327 322 194 154 261 362 320))
                                      (.splitE
                                        (.leaf true 327 322 195 155 263 363 320)
                                        (.leaf false 327 322 1 1 1 1 256)))
                                    (.leaf false 328 321 1 1 1 1 256))))
                              (.splitE
                                (.splitD
                                  (.splitE
                                    (.leaf true 326 323 199 158 270 366 320)
                                    (.splitD
                                      (.splitE
                                        (.leaf true 326 323 197 156 267 365 320)
                                        (.leaf true 327 322 196 156 265 364 320))
                                      (.leaf false 326 323 1 1 1 1 256)))
                                  (.leaf false 326 323 1 1 1 1 256))
                                (.leaf false 327 322 1 1 1 1 256))))
                          (.leaf false 326 324 1 1 1 1 256))
                        (.splitD
                          (.splitE
                            (.leaf false 329 320 1 1 1 1 256)
                            (.leaf false 332 317 1 1 1 1 256))
                          (.leaf false 331 319 1 1 1 1 256)))
                      (.leaf false 328 322 1 1 1 1 256))
                    (.leaf false 338 311 1 1 1 1 256)))
                (.leaf false 353 295 1 1 1 1 256)))
            (.leaf false 383 264 1 1 1 1 256))
          (.splitE
            (.splitD
              (.splitE
                (.splitD
                  (.splitE
                    (.leaf false 328 322 1 1 1 1 256)
                    (.leaf false 338 312 1 1 1 1 256))
                  (.leaf false 333 318 1 1 1 1 256))
                (.leaf false 353 297 1 1 1 1 256))
              (.splitE
                (.leaf false 333 320 1 1 1 1 256)
                (.leaf false 353 299 1 1 1 1 256)))
            (.leaf false 382 267 1 1 1 1 256)))
        (.leaf false 442 204 1 1 1 1 256))
      (.leaf false 511 81 1 1 1 1 256))
    (.leaf false 511 1 1 1 1 1 256))

end CollatzTwoWindow
